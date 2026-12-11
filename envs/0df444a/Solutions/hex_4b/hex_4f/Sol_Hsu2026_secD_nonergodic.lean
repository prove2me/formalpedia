-- Prove2me | solution 1 for Hsu2026.secD_nonergodic
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T08:55:49.907236+00:00
-- url     : https://prove2.me/submissions/a6ebabdb-3c66-453f-a9d3-fee9f1b4426e

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs

namespace Hsu2026
open Matrix

variable {n : ℕ}

lemma mem_consequent {A : Mat n} {I : Finset (Fin n)} {j : Fin n} :
    j ∈ consequent A I ↔ ∃ i ∈ I, 0 < A i j := by
  simp [consequent]

lemma consequent_mono {A : Mat n} {I I' : Finset (Fin n)} (h : I ⊆ I') :
    consequent A I ⊆ consequent A I' := by
  intro j hj
  obtain ⟨i, hi, hp⟩ := mem_consequent.1 hj
  exact mem_consequent.2 ⟨i, h hi, hp⟩

lemma consequent_nonempty {A : Mat n} (hA : IsStochastic A) {I : Finset (Fin n)}
    (hI : I.Nonempty) : (consequent A I).Nonempty := by
  obtain ⟨i, hi⟩ := hI
  by_contra hne
  have hall : ∀ j, A i j ≤ 0 := by
    intro j
    by_contra hj
    exact hne ⟨j, mem_consequent.2 ⟨i, hi, lt_of_not_ge hj⟩⟩
  have : ∑ j, A i j ≤ 0 := Finset.sum_nonpos fun j _ => hall j
  rw [hA.2 i] at this
  norm_num at this

/-- Iterated consequent sets along a list of factors. -/
noncomputable def reach : List (Mat n) → Finset (Fin n) → Finset (Fin n)
  | [], I => I
  | A :: Ls, I => reach Ls (consequent A I)

lemma prod_nonneg : ∀ (Ls : List (Mat n)), (∀ A ∈ Ls, ∀ i j, 0 ≤ A i j) →
    ∀ i j, 0 ≤ Ls.prod i j
  | [], _ => by
    intro i j
    simp only [List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | A :: Ls, h => by
    intro i j
    rw [List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (h A (by simp) i k)
        (prod_nonneg Ls (fun B hB => h B (List.mem_cons_of_mem _ hB)) k j)

lemma mul_pos_iff_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne ha ?_, lt_of_le_of_ne hb ?_⟩
    · rintro rfl; simp at h
    · rintro rfl; simp at h
  · rintro ⟨h1, h2⟩; exact mul_pos h1 h2

lemma reach_spec : ∀ (Ls : List (Mat n)), (∀ A ∈ Ls, ∀ i j, 0 ≤ A i j) →
    ∀ (I : Finset (Fin n)) (l : Fin n), l ∈ reach Ls I ↔ ∃ i ∈ I, 0 < Ls.prod i l
  | [], _ => by
    intro I l
    simp only [reach, List.prod_nil, Matrix.one_apply]
    constructor
    · intro h; exact ⟨l, h, by simp⟩
    · rintro ⟨i, hi, hp⟩
      split_ifs at hp with hil
      · exact hil ▸ hi
      · norm_num at hp
  | A :: Ls, h => by
    intro I l
    have hLs : ∀ B ∈ Ls, ∀ i j, 0 ≤ B i j := fun B hB => h B (List.mem_cons_of_mem _ hB)
    have hA : ∀ i j, 0 ≤ A i j := h A (by simp)
    simp only [reach]
    rw [reach_spec Ls hLs, List.prod_cons]
    constructor
    · rintro ⟨k, hk, hp⟩
      obtain ⟨i, hi, hik⟩ := mem_consequent.1 hk
      refine ⟨i, hi, ?_⟩
      rw [Matrix.mul_apply]
      exact Finset.sum_pos' (fun m _ => mul_nonneg (hA i m) (prod_nonneg Ls hLs m l))
        ⟨k, Finset.mem_univ _, mul_pos hik hp⟩
    · rintro ⟨i, hi, hp⟩
      rw [Matrix.mul_apply] at hp
      obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun m _ => mul_nonneg (hA i m) (prod_nonneg Ls hLs m l))).1 hp
      rw [mul_pos_iff_nonneg (hA i k) (prod_nonneg Ls hLs k l)] at hk
      exact ⟨k, mem_consequent.2 ⟨i, hi, hk.1⟩, hk.2⟩

lemma reach_nonempty {K : Set (Mat n)} (hK : IsCrossSarymsakov K) :
    ∀ (Ls : List (Mat n)), (∀ A ∈ Ls, A ∈ K) → ∀ I : Finset (Fin n), I.Nonempty →
      (reach Ls I).Nonempty
  | [], _ => fun _ h => h
  | A :: Ls, h => fun I hI =>
    reach_nonempty hK Ls (fun B hB => h B (List.mem_cons_of_mem _ hB)) _
      (consequent_nonempty (hK.2.1 A (h A (by simp))) hI)

lemma reach_persist {K : Set (Mat n)} (hK : IsCrossSarymsakov K) :
    ∀ (As Bs : List (Mat n)), As.length = Bs.length → (∀ A ∈ As, A ∈ K) → (∀ B ∈ Bs, B ∈ K) →
      ∀ I J : Finset (Fin n), (I ∩ J).Nonempty → (reach As I ∩ reach Bs J).Nonempty
  | [], [], _, _, _ => fun _ _ h => h
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | A :: As, B :: Bs, hl, hA, hB => by
    intro I J hIJ
    obtain ⟨a, ha⟩ := hIJ
    rw [Finset.mem_inter] at ha
    have hAK := hA A (by simp)
    have hBK := hB B (by simp)
    obtain ⟨x, hx⟩ := (hK.2.2 A hAK B hBK).1 a
    rw [Finset.mem_inter] at hx
    simp only [reach]
    refine reach_persist hK As Bs (by simpa using hl)
      (fun C hC => hA C (List.mem_cons_of_mem _ hC))
      (fun C hC => hB C (List.mem_cons_of_mem _ hC)) _ _ ⟨x, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
    · exact consequent_mono (Finset.singleton_subset_iff.2 ha.1) hx.1
    · exact consequent_mono (Finset.singleton_subset_iff.2 ha.2) hx.2

lemma reach_grow {K : Set (Mat n)} (hK : IsCrossSarymsakov K) :
    ∀ (As Bs : List (Mat n)), As.length = Bs.length → (∀ A ∈ As, A ∈ K) → (∀ B ∈ Bs, B ∈ K) →
      ∀ I J : Finset (Fin n), I.Nonempty → J.Nonempty →
        (reach As I ∩ reach Bs J).Nonempty ∨
          (I ∪ J).card + As.length ≤ (reach As I ∪ reach Bs J).card
  | [], [], _, _, _ => fun I J _ _ => by
    by_cases h : (I ∩ J).Nonempty
    · exact Or.inl h
    · right; simp [reach]
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | A :: As, B :: Bs, hl, hA, hB => by
    intro I J hI hJ
    have hl' : As.length = Bs.length := by simpa using hl
    have hA' : ∀ C ∈ As, C ∈ K := fun C hC => hA C (List.mem_cons_of_mem _ hC)
    have hB' : ∀ C ∈ Bs, C ∈ K := fun C hC => hB C (List.mem_cons_of_mem _ hC)
    have hAK := hA A (by simp)
    have hBK := hB B (by simp)
    by_cases h : (I ∩ J).Nonempty
    · exact Or.inl (reach_persist hK _ _ hl hA hB I J h)
    · have hdisj : Disjoint I J := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.1 h
      simp only [reach, List.length_cons]
      rcases (hK.2.2 A hAK B hBK).2 I J hI hJ hdisj with h8 | h9
      · exact Or.inl (reach_persist hK As Bs hl' hA' hB' _ _ h8)
      · rcases reach_grow hK As Bs hl' hA' hB' _ _ (consequent_nonempty (hK.2.1 A hAK) hI)
          (consequent_nonempty (hK.2.1 B hBK) hJ) with h' | h'
        · exact Or.inl h'
        · right; omega

/-- **Lemma 1.** For a cross-Sarymsakov family, every row of `A₀ ⋯ A_{H-1}` overlaps every row
of `B₀ ⋯ B_{H-1}` (`H = n - 1`) for arbitrary factors from the family. -/
theorem lemma1 (hn : 2 ≤ n) (K : Set (Mat n)) (hK : IsCrossSarymsakov K)
    (As Bs : Fin (n - 1) → Mat n) (hA : ∀ t, As t ∈ K) (hB : ∀ t, Bs t ∈ K) (i j : Fin n) :
    ∃ l, 0 < (List.ofFn As).prod i l ∧ 0 < (List.ofFn Bs).prod j l := by
  have hAl : ∀ A ∈ List.ofFn As, A ∈ K := by
    intro A hA'; obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hA'; exact hA t
  have hBl : ∀ B ∈ List.ofFn Bs, B ∈ K := by
    intro B hB'; obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hB'; exact hB t
  have hlen : (List.ofFn As).length = (List.ofFn Bs).length := by simp
  have hnn : ∀ (Ls : List (Mat n)), (∀ A ∈ Ls, A ∈ K) → ∀ A ∈ Ls, ∀ i j, 0 ≤ A i j :=
    fun Ls h A hA => (hK.2.1 A (h A hA)).1
  have key : (reach (List.ofFn As) {i} ∩ reach (List.ofFn Bs) {j}).Nonempty := by
    by_cases hij : i = j
    · subst hij
      exact reach_persist hK _ _ hlen hAl hBl _ _ (by simp)
    · rcases reach_grow hK _ _ hlen hAl hBl {i} {j} (by simp) (by simp) with h | h
      · exact h
      · exfalso
        have h2 : ({i} ∪ {j} : Finset (Fin n)).card = 2 := by
          rw [← Finset.insert_eq]; exact Finset.card_pair hij
        have hle := Finset.card_le_univ (reach (List.ofFn As) {i} ∪ reach (List.ofFn Bs) {j})
        simp only [Fintype.card_fin, List.length_ofFn, h2] at h hle
        omega
  obtain ⟨l, hl⟩ := key
  rw [Finset.mem_inter, reach_spec _ (hnn _ hAl), reach_spec _ (hnn _ hBl)] at hl
  obtain ⟨⟨i', hi', hpi⟩, ⟨j', hj', hpj⟩⟩ := hl
  rw [Finset.mem_singleton] at hi' hj'
  subst hi' hj'
  exact ⟨l, hpi, hpj⟩

lemma sharp_pos (i j : Fin n) : 0 < sharpMatrix n i j ↔ j.val ≤ i.val ∧ i.val ≤ j.val + 1 := by
  unfold sharpMatrix
  simp only [Fin.ext_iff]
  split_ifs <;> simp <;> omega

lemma sharp_nonneg (i j : Fin n) : 0 ≤ sharpMatrix n i j := by
  unfold sharpMatrix; split_ifs <;> norm_num

lemma sharp_stochastic : IsStochastic (sharpMatrix n) := by
  refine ⟨sharp_nonneg, fun i => ?_⟩
  by_cases hi : i.val = 0
  · have : ∀ j, sharpMatrix n i j = if j = i then 1 else 0 := by
      intro j; unfold sharpMatrix; rw [if_pos hi]; simp only [Fin.ext_iff, hi]
    simp [this]
  · have hlt : i.val - 1 < n := by omega
    have : ∀ j, sharpMatrix n i j =
        (if j = i then 1 / 2 else 0) + (if j = ⟨i.val - 1, hlt⟩ then 1 / 2 else 0) := by
      intro j; unfold sharpMatrix; rw [if_neg hi]
      simp only [Fin.ext_iff]
      split_ifs <;> (try norm_num) <;> omega
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num

lemma sharp_mem_consequent (I : Finset (Fin n)) (j : Fin n) :
    j ∈ consequent (sharpMatrix n) I ↔ ∃ i ∈ I, j.val ≤ i.val ∧ i.val ≤ j.val + 1 := by
  rw [mem_consequent]; simp only [sharp_pos]

lemma subset_sharp_consequent (I : Finset (Fin n)) : I ⊆ consequent (sharpMatrix n) I :=
  fun i hi => (sharp_mem_consequent I i).2 ⟨i, hi, le_refl _, by omega⟩

lemma zero_mem_of_closed {I : Finset (Fin n)} (hI : I.Nonempty)
    (hc : consequent (sharpMatrix n) I = I) : ∃ z ∈ I, z.val = 0 := by
  refine ⟨I.min' hI, I.min'_mem hI, ?_⟩
  by_contra h0
  set m := I.min' hI
  have hlt : m.val - 1 < n := by omega
  have hmem : (⟨m.val - 1, hlt⟩ : Fin n) ∈ I := by
    rw [← hc, sharp_mem_consequent]
    exact ⟨m, I.min'_mem hI, by simp, by simp; omega⟩
  have := I.min'_le _ hmem
  rw [Fin.le_iff_val_le_val] at this
  simp at this; omega

/-- Section III-D: the sharpness matrix `S` is Sarymsakov. -/
theorem sharp_isSarymsakov : IsSarymsakov (sharpMatrix n) := by
  refine ⟨sharp_stochastic, fun I J hI hJ hdisj => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hcard⟩ := hcon
  set FI := consequent (sharpMatrix n) I
  set FJ := consequent (sharpMatrix n) J
  have hdF : Disjoint FI FJ := by
    rw [Finset.disjoint_iff_inter_eq_empty]; exact hne
  have hsI : I ⊆ FI := subset_sharp_consequent I
  have hsJ : J ⊆ FJ := subset_sharp_consequent J
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdF] at hcard
  have h1 := Finset.card_le_card hsI
  have h2 := Finset.card_le_card hsJ
  have eI : FI = I := (Finset.eq_of_subset_of_card_le hsI (by omega)).symm
  have eJ : FJ = J := (Finset.eq_of_subset_of_card_le hsJ (by omega)).symm
  obtain ⟨z, hz, hz0⟩ := zero_mem_of_closed hI eI
  obtain ⟨w, hw, hw0⟩ := zero_mem_of_closed hJ eJ
  have : z = w := Fin.ext (by omega)
  subst this
  exact Finset.disjoint_left.1 hdisj hz hw

lemma sharp_reach (k : ℕ) : ∀ (I : Finset (Fin n)) (l : Fin n),
    l ∈ reach (List.replicate k (sharpMatrix n)) I ↔ ∃ i ∈ I, l.val ≤ i.val ∧ i.val ≤ l.val + k := by
  induction k with
  | zero =>
    intro I l
    simp only [List.replicate_zero, reach, add_zero]
    constructor
    · intro h; exact ⟨l, h, le_refl _, le_refl _⟩
    · rintro ⟨i, hi, h1, h2⟩
      have : i = l := Fin.ext (by omega)
      exact this ▸ hi
  | succ k ih =>
    intro I l
    simp only [List.replicate_succ, reach]
    rw [ih]
    constructor
    · rintro ⟨m, hm, h1, h2⟩
      obtain ⟨i, hi, h3, h4⟩ := (sharp_mem_consequent I m).1 hm
      exact ⟨i, hi, by omega, by omega⟩
    · rintro ⟨i, hi, h1, h2⟩
      have hlt : max l.val (i.val - 1) < n := by have := i.isLt; have := l.isLt; omega
      refine ⟨⟨max l.val (i.val - 1), hlt⟩, (sharp_mem_consequent I _).2 ⟨i, hi, ?_, ?_⟩, ?_, ?_⟩ <;>
        simp only <;> omega

lemma sharp_pow_pos (k : ℕ) (i l : Fin n) :
    0 < (sharpMatrix n ^ k) i l ↔ l.val ≤ i.val ∧ i.val ≤ l.val + k := by
  have hnn : ∀ A ∈ List.replicate k (sharpMatrix n), ∀ i j, 0 ≤ A i j := by
    intro A hA; rw [List.eq_of_mem_replicate hA]; exact sharp_nonneg
  have h := reach_spec _ hnn {i} l
  rw [List.prod_replicate, sharp_reach] at h
  simp only [Finset.mem_singleton, exists_eq_left] at h
  exact h.symm

/-- Section III-D sharpness: for `k < n - 1` the first and last rows of `S^k` have disjoint
supports, while at `k = n - 1` every row has a positive first entry. -/
theorem sharp_bound (hn : 2 ≤ n) :
    (∀ k < n - 1, ∀ l : Fin n,
      ¬ (0 < (sharpMatrix n ^ k) ⟨0, by omega⟩ l ∧ 0 < (sharpMatrix n ^ k) ⟨n - 1, by omega⟩ l)) ∧
    ∀ i : Fin n, 0 < (sharpMatrix n ^ (n - 1)) i ⟨0, by omega⟩ := by
  constructor
  · intro k hk l ⟨h1, h2⟩
    rw [sharp_pow_pos] at h1 h2
    simp at h1 h2; omega
  · intro i
    rw [sharp_pow_pos]; simp; omega

/-- (10): `‖p - q‖₁ = 2[1 - o(p, q)]` for probability rows. -/
theorem l1_eq_two_mul_one_sub_overlap {p q : Fin n → ℝ} (hp : IsProbRow p) (hq : IsProbRow q) :
    l1norm (p - q) = 2 * (1 - overlap p q) := by
  have key : ∀ a b : ℝ, |a - b| = a + b - 2 * min a b := by
    intro a b; rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold l1norm overlap
  simp only [Pi.sub_apply, key, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2]
  ring

/-- A family of stochastic matrices with all entries positive is cross-Sarymsakov. -/
theorem positive_family_cross (K : Set (Mat n)) (hne : K.Nonempty)
    (hs : ∀ A ∈ K, IsStochastic A) (hpos : ∀ A ∈ K, ∀ i j, 0 < A i j) : IsCrossSarymsakov K := by
  refine ⟨hne, hs, fun A hA B hB => ⟨fun i => ⟨i, ?_⟩, fun I J hI _ _ => Or.inl ?_⟩⟩
  · rw [Finset.mem_inter, mem_consequent, mem_consequent]
    exact ⟨⟨i, by simp, hpos A hA i i⟩, ⟨i, by simp, hpos B hB i i⟩⟩
  · obtain ⟨i, hi⟩ := hI
    obtain ⟨j, hj⟩ := ‹J.Nonempty›
    refine ⟨i, Finset.mem_inter.2 ⟨mem_consequent.2 ⟨i, hi, hpos A hA i i⟩,
      mem_consequent.2 ⟨j, hj, hpos B hB j i⟩⟩⟩

/-! ## The scrambling pair `A = 1 e₁ᵀ`, `B = 1 e₂ᵀ` (Section II-B) -/

/-- The matrix `1 e_cᵀ`. -/
def colMat (c : Fin n) : Mat n := fun _ j => if j = c then 1 else 0

lemma colMat_mul (c : Fin n) : colMat c * colMat c = colMat c := by
  ext i j
  simp only [colMat, Matrix.mul_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma colMat_pow (c : Fin n) (L : ℕ) (hL : 1 ≤ L) : colMat c ^ L = colMat c := by
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp
    · rw [pow_succ, ih h, colMat_mul]

lemma colMat_stochastic (c : Fin n) : IsStochastic (colMat c) :=
  ⟨fun _ _ => by unfold colMat; split_ifs <;> norm_num, fun _ => by simp [colMat]⟩

/-- Section II-B: `A = 1e₁ᵀ` and `B = 1e₂ᵀ` are scrambling, `A^L = A` and `B^L = B`, their rows
have disjoint supports for every `L ≥ 1`, and the pair fails (7), so `{A, B}` is not
cross-Sarymsakov. -/
theorem scrambling_pair (hn : 2 ≤ n) :
    let A : Mat n := fun _ j => if j = ⟨0, by omega⟩ then 1 else 0
    let B : Mat n := fun _ j => if j = ⟨1, by omega⟩ then 1 else 0
    IsScrambling A ∧ IsScrambling B ∧ (∀ L, 1 ≤ L → A ^ L = A ∧ B ^ L = B) ∧
      (∀ L, 1 ≤ L → ∀ i j l, ¬ (0 < (A ^ L) i l ∧ 0 < (B ^ L) j l)) ∧
      ¬ IsCrossSarymsakov ({A, B} : Set (Mat n)) := by
  intro A B
  have hA : A = colMat ⟨0, by omega⟩ := rfl
  have hB : B = colMat ⟨1, by omega⟩ := rfl
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [hA, hB]
  refine ⟨⟨colMat_stochastic _, fun i j => ⟨⟨0, by omega⟩, by simp [colMat], by simp [colMat]⟩⟩,
    ⟨colMat_stochastic _, fun i j => ⟨⟨1, by omega⟩, by simp [colMat], by simp [colMat]⟩⟩,
    fun L hL => ⟨colMat_pow _ L hL, colMat_pow _ L hL⟩, ?_, ?_⟩
  · intro L hL i j l ⟨h1, h2⟩
    rw [colMat_pow _ L hL] at h1 h2
    simp only [colMat] at h1 h2
    split_ifs at h1 h2 with ha hb
    all_goals first | exact h01 (ha.symm.trans hb) | exact (lt_irrefl _ h1).elim | exact (lt_irrefl _ h2).elim
  · intro hK
    obtain ⟨x, hx⟩ := (hK.2.2 (colMat ⟨0, by omega⟩) (by simp)
      (colMat ⟨1, by omega⟩) (by simp)).1 ⟨0, by omega⟩
    rw [Finset.mem_inter, mem_consequent, mem_consequent] at hx
    obtain ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ := hx
    simp only [colMat] at ha hb
    split_ifs at ha hb with h1 h2
    all_goals first | exact h01 (h1.symm.trans h2) | exact (lt_irrefl _ ha).elim | exact (lt_irrefl _ hb).elim

/-! ## Example 1 -/

/-- Example 1, (37): `P(u) P(v) = 1 π_d` for all `u, v`. -/
theorem ex1_prod (u v : ℝ) : ex1Mat u * ex1Mat v = fun _ j => ex1Target j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1Mat, ex1Target, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem ex1_stochastic (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : IsStochastic (ex1Mat u) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ex1Mat] <;> linarith
  · fin_cases i <;> simp [ex1Mat, Fin.sum_univ_three] <;> ring

lemma probRow3 {μ : Fin 3 → ℝ} (h : IsProbRow μ) : μ 0 + μ 1 + μ 2 = 1 := by
  have := h.2; simpa [Fin.sum_univ_three] using this

/-- Example 1, (36): `T(μ) = π_d + √μ₃ (μ₁ - μ₂) [1/4, 1/4, -1/2]`. -/
theorem ex1_map (μ : Fin 3 → ℝ) (hμ : IsProbRow μ) :
    chainMap ex1Chain μ =
      fun j => ex1Target j + Real.sqrt (μ 2) * (μ 0 - μ 1) * ![1 / 4, 1 / 4, -1 / 2] j := by
  have h := probRow3 hμ
  funext j
  fin_cases j
  · simp [chainMap, ex1Chain, ex1Mat, ex1Target, vecMul, dotProduct, Fin.sum_univ_three]
    linear_combination (1 / 4 : ℝ) * h
  · simp [chainMap, ex1Chain, ex1Mat, ex1Target, vecMul, dotProduct, Fin.sum_univ_three]
    linear_combination (1 / 4 : ℝ) * h
  · simp [chainMap, ex1Chain, ex1Mat, ex1Target, vecMul, dotProduct, Fin.sum_univ_three]
    linear_combination (1 / 2 : ℝ) * h

/-- Example 1, (38): `π_d` is invariant and every initial distribution reaches it in two steps. -/
theorem ex1_two_step :
    chainMap ex1Chain ex1Target = ex1Target ∧
      ∀ μ, IsProbRow μ → (chainMap ex1Chain)^[2] μ = ex1Target := by
  constructor
  · funext j
    fin_cases j <;>
      simp [chainMap, ex1Chain, ex1Mat, ex1Target, vecMul, dotProduct, Fin.sum_univ_three] <;> ring
  · intro μ hμ
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    unfold chainMap
    rw [Matrix.vecMul_vecMul]
    unfold ex1Chain
    rw [ex1_prod]
    funext j
    simp only [vecMul, dotProduct]
    rw [← Finset.sum_mul, hμ.2, one_mul]

lemma ex1_row_dist (a : ℝ) (ha : 0 ≤ a) (i : Fin 3) :
    l1norm (ex1Mat a i - ex1Mat 0 i) = if i = 2 then 0 else a := by
  fin_cases i
  · simp [l1norm, ex1Mat, Fin.sum_univ_three]
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · simp [l1norm, ex1Mat, Fin.sum_univ_three]
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · simp [l1norm, ex1Mat]

/-- Example 1, (39): with `ν = [1, 0, 0]` and `μ_h = [1 - h, 0, h]`,
`d_r(P_{μ_h}, P_ν) / ‖μ_h - ν‖₁ = 1/(2√h)` and
`‖T(μ_h) - T(ν)‖₁ / ‖μ_h - ν‖₁ = (1 - h)/(2√h)` (40). -/
theorem ex1_sensitivity (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    rowDist (ex1Chain ![1 - h, 0, h]) (ex1Chain ![1, 0, 0]) / l1norm (![1 - h, 0, h] - ![1, 0, 0])
        = 1 / (2 * Real.sqrt h) ∧
      l1norm (chainMap ex1Chain ![1 - h, 0, h] - chainMap ex1Chain ![1, 0, 0]) /
          l1norm (![1 - h, 0, h] - ![1, 0, 0]) = (1 - h) / (2 * Real.sqrt h) := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 h0
  have hss : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt h0.le
  have hd : l1norm (![1 - h, 0, h] - ![1, 0, 0]) = 2 * h := by
    simp [l1norm, Fin.sum_univ_three, abs_of_pos h0]; ring
  have hr : rowDist (ex1Chain ![1 - h, 0, h]) (ex1Chain ![1, 0, 0]) = Real.sqrt h := by
    unfold rowDist ex1Chain
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.sqrt_zero]
    apply le_antisymm
    · apply ciSup_le
      intro i; rw [ex1_row_dist _ hs.le]; split_ifs <;> linarith
    · have := le_ciSup (Set.finite_range fun i => l1norm (ex1Mat (Real.sqrt h) i - ex1Mat 0 i)).bddAbove 0
      rw [ex1_row_dist _ hs.le] at this
      simpa using this
  have ht : l1norm (chainMap ex1Chain ![1 - h, 0, h] - chainMap ex1Chain ![1, 0, 0]) =
      Real.sqrt h * (1 - h) := by
    have hp1 : IsProbRow ![1 - h, 0, h] :=
      ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]⟩
    have hp2 : IsProbRow (![1, 0, 0] : Fin 3 → ℝ) :=
      ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩
    rw [ex1_map _ hp1, ex1_map _ hp2]
    simp [l1norm, Fin.sum_univ_three, abs_mul, abs_of_pos hs, abs_of_pos (sub_pos.2 h1)]
    ring
  refine ⟨?_, ?_⟩
  · rw [hr, hd]; field_simp; nlinarith
  · rw [ht, hd]; field_simp; nlinarith

/-- Example 1: the one-step sensitivity is unbounded, `λ₁⋆ = ∞`. -/
theorem ex1_lambda1_infinite (M : ℝ) :
    ∃ μ ν : Fin 3 → ℝ, IsProbRow μ ∧ IsProbRow ν ∧ μ ≠ ν ∧
      M * l1norm (μ - ν) < rowDist (ex1Chain μ) (ex1Chain ν) := by
  set s : ℝ := 1 / (2 * (|M| + 1)) with hsdef
  have hM : 0 ≤ |M| := abs_nonneg M
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [hsdef, div_lt_one (by positivity)]; linarith
  set h := s ^ 2 with hhdef
  have h0 : 0 < h := by positivity
  have h1 : h < 1 := by nlinarith
  have hsq : Real.sqrt h = s := by rw [hhdef, Real.sqrt_sq hs0.le]
  obtain ⟨e1, _⟩ := ex1_sensitivity h h0 h1
  have hd : l1norm (![1 - h, 0, h] - ![1, 0, 0]) = 2 * h := by
    simp [l1norm, Fin.sum_univ_three, abs_of_pos h0]; ring
  rw [hd, hsq] at e1
  have hpos : 0 < 2 * h := by positivity
  have hr : rowDist (ex1Chain ![1 - h, 0, h]) (ex1Chain ![1, 0, 0]) = s := by
    field_simp at e1; nlinarith
  refine ⟨![1 - h, 0, h], ![1, 0, 0],
    ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]⟩,
    ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩, ?_, ?_⟩
  · intro he
    have := congrFun he 2
    simp at this; linarith
  · rw [hd, hr]
    have hMs : M * s ≤ |M| * s := mul_le_mul_of_nonneg_right (le_abs_self M) hs0.le
    have hkey : 2 * (|M| + 1) * s = 1 := by rw [hsdef]; field_simp
    nlinarith

/-! ## Example 2 -/

/-- Example 2, (44): for `γ > 0`, the Corollary 1 condition `4γ + 4γ² < 2(1/2 - γ)²` holds
exactly when `γ < (√10 - 3)/2`; at `γ = 1/20` the overlap bound is `81/200`, the sensitivity bound
`21/100`, and the rate `161/200` (45). -/
theorem ex2_gain (γ : ℝ) (hγ : 0 < γ) :
    (4 * γ + 4 * γ ^ 2 < 2 * (1 / 2 - γ) ^ 2 ↔ γ < (Real.sqrt 10 - 3) / 2) ∧
      2 * (1 / 2 - (1 / 20 : ℝ)) ^ 2 = 81 / 200 ∧ 4 * (1 / 20 : ℝ) + 4 * (1 / 20) ^ 2 = 21 / 100 ∧
      1 - 81 / 200 + 21 / 100 = (161 / 200 : ℝ) := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h3 : 3 < Real.sqrt 10 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by norm_num, by norm_num, by norm_num⟩
  · by_contra hc; push Not at hc; nlinarith
  · nlinarith

/-! ## Example 3 -/

/-- Example 3, (48): the two-step product `P(u) P(v)` with `β = 1/10`, `a = 9/10`. -/
theorem ex3_prod (u v : ℝ) :
    ex3Mat u * ex3Mat v =
      !![9 / 10, v / 10, (1 - v) / 10;
         9 / 100, 9 / 10 + (1 - u + u * v) / 100, u * (1 - v) / 100;
         9 / 100, 9 / 10 + v / 100, (1 - v) / 100] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex3Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem ex3_stochastic (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : IsStochastic (ex3Mat u) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ex3Mat] <;> linarith
  · fin_cases i <;> simp [ex3Mat, Fin.sum_univ_three] <;> ring

/-- Example 3: all first-column entries of `P(u)P(v)` are at least `βa = 9/100`; rows one and two of
`P(0)²` have overlap exactly `9/100`; rows one and two of `P(0)` have overlap `0`; and the
bounds (49) are `4β²(1+β) = 11/250 < 9/100` and `1 - 9/100 + 11/250 = 477/500`. -/
theorem ex3_overlap (u v : ℝ) :
    (∀ i, 9 / 100 ≤ (ex3Mat u * ex3Mat v) i 0) ∧
      overlap ((ex3Mat 0 * ex3Mat 0) 0) ((ex3Mat 0 * ex3Mat 0) 1) = 9 / 100 ∧
      overlap (ex3Mat 0 0) (ex3Mat 0 1) = 0 ∧
      4 * (1 / 10 : ℝ) ^ 2 * (1 + 1 / 10) = 11 / 250 ∧ (11 / 250 : ℝ) < 9 / 100 ∧
      1 - 9 / 100 + 11 / 250 = (477 / 500 : ℝ) := by
  refine ⟨fun i => ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [ex3_prod]; fin_cases i <;> norm_num
  · rw [ex3_prod]; simp [overlap, Fin.sum_univ_three]; norm_num
  · simp [overlap, ex3Mat, Fin.sum_univ_three]; norm_num

/-- Example 3, (47): any stochastic matrix supported on `B⁰ ∧ B¹ = [[0,1,0],[1,0,0],[1,1,0]]` makes
states one and two alternate: rows one and two of every power have disjoint supports. -/
theorem ex3_alternate (M : Mat 3) (hM : IsStochastic M)
    (hsupp : M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0) (k : ℕ) (l : Fin 3) :
    ¬ (0 < (M ^ k) 0 l ∧ 0 < (M ^ k) 1 l) := by
  obtain ⟨h00, h02, h11, h12, _⟩ := hsupp
  have r0 := hM.2 0
  have r1 := hM.2 1
  simp only [Fin.sum_univ_three, h00, h02, h11, h12] at r0 r1
  have h01 : M 0 1 = 1 := by linarith
  have h10 : M 1 0 = 1 := by linarith
  have key : ∀ k : ℕ, ((M ^ k) 0 = (M ^ k) 0 ∧ True) →
      (∀ j, (M ^ (k + 1)) 0 j = (M ^ k) 1 j) ∧ (∀ j, (M ^ (k + 1)) 1 j = (M ^ k) 0 j) := by
    intro k _
    constructor <;> intro j <;> rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three] <;>
      simp [h00, h01, h02, h10, h11, h12]
  have alt : ∀ k : ℕ, ∀ j, (0 < (M ^ k) 0 j → j = (if k % 2 = 0 then 0 else 1)) ∧
      (0 < (M ^ k) 1 j → j = (if k % 2 = 0 then 1 else 0)) := by
    intro k
    induction k with
    | zero =>
      intro j
      fin_cases j <;> simp
    | succ k ih =>
      intro j
      obtain ⟨e0, e1⟩ := key k ⟨rfl, trivial⟩
      rw [e0, e1]
      obtain ⟨a, b⟩ := ih j
      constructor
      · intro hp; have := b hp; rw [this]; split_ifs <;> omega
      · intro hp; have := a hp; rw [this]; split_ifs <;> omega
  rintro ⟨p0, p1⟩
  have e0 := (alt k l).1 p0
  have e1 := (alt k l).2 p1
  rw [e0] at e1
  split_ifs at e1 <;> simp at e1

/-! ## Section III-D -/

lemma secDf_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 3 / 32 ≤ secDf x ∧ secDf x ≤ 29 / 32 := by
  unfold secDf
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h1)]

lemma probRow2 {μ : Fin 2 → ℝ} (h : IsProbRow μ) : 0 ≤ μ 0 ∧ μ 0 ≤ 1 := by
  have hs := h.2; simp [Fin.sum_univ_two] at hs
  exact ⟨h.1 0, by linarith [h.1 1]⟩

/-- Section III-D: every entry of `P_μ` is at least `3/32`, so the chain is stochastic with complete
support; it is continuous and its image is cross-Sarymsakov; and every two rows of any two kernels
have common mass at least `α₁⋆ = 3/16`. -/
theorem secD_overlap :
    (∀ μ, IsProbRow μ → IsStochastic (secDChain μ) ∧ ∀ i j, 3 / 32 ≤ secDChain μ i j) ∧
      Continuous secDChain ∧
      (∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j, 3 / 16 ≤ overlap (secDChain μ i) (secDChain ν j)) := by
  refine ⟨fun μ hμ => ?_, ?_, fun μ ν hμ hν i j => ?_⟩
  · obtain ⟨b0, b1⟩ := secDf_bounds _ (probRow2 hμ).1 (probRow2 hμ).2
    refine ⟨⟨fun i j => ?_, fun i => ?_⟩, fun i j => ?_⟩
    · fin_cases j <;> simp [secDChain] <;> linarith
    · simp [secDChain, Fin.sum_univ_two]
    · fin_cases j <;> simp [secDChain] <;> linarith
  · unfold secDChain secDf
    fun_prop
  · obtain ⟨a0, a1⟩ := secDf_bounds _ (probRow2 hμ).1 (probRow2 hμ).2
    obtain ⟨b0, b1⟩ := secDf_bounds _ (probRow2 hν).1 (probRow2 hν).2
    simp only [overlap, secDChain, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases le_total (secDf (μ 0)) (secDf (ν 0)) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)]; linarith
    · rw [min_eq_right h, min_eq_left (by linarith)]; linarith

/-- Section III-D: the chain has three distinct invariant distributions `[x, 1 - x]` with
`x = 1/4, 1/2, 3/4`, the three roots of `f(x) = x`. -/
theorem secD_three_invariant :
    let π₁ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let π₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let π₃ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    (IsProbRow π₁ ∧ chainMap secDChain π₁ = π₁) ∧ (IsProbRow π₂ ∧ chainMap secDChain π₂ = π₂) ∧
      (IsProbRow π₃ ∧ chainMap secDChain π₃ = π₃) ∧ π₁ ≠ π₂ ∧ π₁ ≠ π₃ ∧ π₂ ≠ π₃ := by
  intro π₁ π₂ π₃
  simp only [π₁, π₂, π₃]
  have inv : ∀ π : Fin 2 → ℝ, π 0 + π 1 = 1 → chainMap secDChain π = ![secDf (π 0), 1 - secDf (π 0)] := by
    intro π hπ
    funext j
    simp only [chainMap, secDChain, vecMul, dotProduct, Fin.sum_univ_two]
    rw [← add_mul, hπ, one_mul]
  refine ⟨⟨⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, ?_⟩,
    ⟨⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, ?_⟩,
    ⟨⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [inv _ (by norm_num)]; funext j; fin_cases j <;> norm_num [secDf]
  · rw [inv _ (by norm_num)]; funext j; fin_cases j <;> norm_num [secDf]
  · rw [inv _ (by norm_num)]; funext j; fin_cases j <;> norm_num [secDf]
  · intro h; have := congrFun h 0; norm_num at this
  · intro h; have := congrFun h 0; norm_num at this
  · intro h; have := congrFun h 0; norm_num at this

/-- Section III-D equality case: with `g(x) = (1 + x²)/3`, the distribution `[x⋆, 1 - x⋆]`,
`x⋆ = (3 - √5)/2`, is invariant, and every two rows of any two kernels have common mass at
least `2/3`. -/
theorem secD_equality_case :
    (IsProbRow ![(3 - Real.sqrt 5) / 2, 1 - (3 - Real.sqrt 5) / 2] ∧
      chainMap secDEqChain ![(3 - Real.sqrt 5) / 2, 1 - (3 - Real.sqrt 5) / 2] =
        ![(3 - Real.sqrt 5) / 2, 1 - (3 - Real.sqrt 5) / 2]) ∧
    ∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      2 / 3 ≤ overlap (secDEqChain μ i) (secDEqChain ν j) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h52 : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h53 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨⟨⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩, ?_⟩, fun μ ν hμ hν i j => ?_⟩
  · fin_cases i <;> simp <;> linarith
  · funext j
    simp only [chainMap, secDEqChain, vecMul, dotProduct, Fin.sum_univ_two]
    rw [← add_mul]
    fin_cases j <;> simp <;> nlinarith
  · obtain ⟨a0, a1⟩ := probRow2 hμ
    obtain ⟨b0, b1⟩ := probRow2 hν
    simp only [overlap, secDEqChain, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases le_total ((1 + μ 0 ^ 2) / 3) ((1 + ν 0 ^ 2) / 3) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)]; nlinarith
    · rw [min_eq_right h, min_eq_left (by linarith)]; nlinarith

lemma row_le_rowDist (A B : Mat n) (i : Fin n) : l1norm (A i - B i) ≤ rowDist A B :=
  le_ciSup (Set.finite_range fun i => l1norm (A i - B i)).bddAbove i

/-- The cross term (27): for nonnegative rows `p, q` with the same total `s`,
`‖pA - qB‖₁ ≤ 2 s (1 - a)` when all cross rows have common mass at least `a`. -/
lemma cross_term {A B : Mat n} (hA : IsStochastic A) (hB : IsStochastic B) {a : ℝ}
    (ha : ∀ i j, a ≤ overlap (A i) (B j)) {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) {s : ℝ} (hps : ∑ i, p i = s) (hqs : ∑ i, q i = s) :
    l1norm (vecMul p A - vecMul q B) ≤ 2 * s * (1 - a) := by
  have hs : 0 ≤ s := hps ▸ Finset.sum_nonneg fun i _ => hp i
  have hrow : ∀ i, IsProbRow (A i) := fun i => ⟨fun j => hA.1 i j, hA.2 i⟩
  have hrowB : ∀ i, IsProbRow (B i) := fun i => ⟨fun j => hB.1 i j, hB.2 i⟩
  have hpair : ∀ i j, l1norm (A i - B j) ≤ 2 * (1 - a) := by
    intro i j; rw [l1_eq_two_mul_one_sub_overlap (hrow i) (hrowB j)]; linarith [ha i j]
  rcases hs.eq_or_lt with h0 | hpos
  · have hp0 : ∀ i, p i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).1 (hps.trans h0.symm) i
        (Finset.mem_univ _)
      exact this
    have hq0 : ∀ i, q i = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hq i).1 (hqs.trans h0.symm) i
        (Finset.mem_univ _)
    have : vecMul p A - vecMul q B = 0 := by
      funext k; simp [vecMul, dotProduct, hp0, hq0]
    rw [this, ← h0]; simp [l1norm]
  · -- `s (pA - qB)_k = ∑_i ∑_j p_i q_j (A_ik - B_jk)`
    have hexp : ∀ k, s * (vecMul p A - vecMul q B) k =
        ∑ i, ∑ j, p i * q j * (A i k - B j k) := by
      intro k
      simp only [Pi.sub_apply, vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [← hqs, Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      · rw [← hps, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    have hbound : s * l1norm (vecMul p A - vecMul q B) ≤ s * (2 * s * (1 - a)) := by
      calc s * l1norm (vecMul p A - vecMul q B)
          = ∑ k, |s * (vecMul p A - vecMul q B) k| := by
            unfold l1norm; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, abs_of_nonneg hs]
        _ = ∑ k, |∑ i, ∑ j, p i * q j * (A i k - B j k)| := by simp only [hexp]
        _ ≤ ∑ k, ∑ i, ∑ j, p i * q j * |A i k - B j k| := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hp i) (hq j))]
        _ = ∑ i, ∑ j, p i * q j * l1norm (A i - B j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold l1norm; rw [Finset.mul_sum]; rfl
        _ ≤ ∑ i, ∑ j, p i * q j * (2 * (1 - a)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (hpair i j) (mul_nonneg (hp i) (hq j))
        _ = s * (2 * s * (1 - a)) := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum, hqs]
            rw [hps]; ring
    exact le_of_mul_le_mul_left hbound hpos

/-- **The one-block estimate (28).** For probability rows `μ, ν` with `d = ‖μ - ν‖₁` and stochastic
`A, B` whose rows have pairwise common mass at least `a` and with `d_r(A, B) ≤ λ d`,
`‖μA - νB‖₁ ≤ [1 - a + λ(1 - d/2)] d`. -/
theorem block_estimate {μ ν : Fin n → ℝ} (hμ : IsProbRow μ) (hν : IsProbRow ν) {A B : Mat n}
    (hA : IsStochastic A) (hB : IsStochastic B) {a lam : ℝ}
    (ha : ∀ i j, a ≤ overlap (A i) (B j))
    (hsens : rowDist A B ≤ lam * l1norm (μ - ν)) :
    l1norm (vecMul μ A - vecMul ν B) ≤
      (1 - a + lam * (1 - l1norm (μ - ν) / 2)) * l1norm (μ - ν) := by
  set d := l1norm (μ - ν) with hd
  set w : Fin n → ℝ := fun i => min (μ i) (ν i) with hw
  have hwsum : ∑ i, w i = 1 - d / 2 := by
    have := l1_eq_two_mul_one_sub_overlap hμ hν
    unfold overlap at this; rw [hd, this]; ring
  have hw0 : ∀ i, 0 ≤ w i := fun i => le_min (hμ.1 i) (hν.1 i)
  have hsplit : vecMul μ A - vecMul ν B =
      vecMul w (A - B) + (vecMul (μ - w) A - vecMul (ν - w) B) := by
    rw [Matrix.vecMul_sub, Matrix.sub_vecMul, Matrix.sub_vecMul]; abel
  have hl1_add : ∀ x y : Fin n → ℝ, l1norm (x + y) ≤ l1norm x + l1norm y := by
    intro x y; unfold l1norm; rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le _ _
  -- first term (26)
  have h1 : l1norm (vecMul w (A - B)) ≤ (1 - d / 2) * (lam * d) := by
    calc l1norm (vecMul w (A - B)) ≤ ∑ i, w i * l1norm ((A - B) i) := by
          unfold l1norm
          simp only [vecMul, dotProduct]
          calc ∑ k, |∑ i, w i * (A - B) i k| ≤ ∑ k, ∑ i, w i * |(A - B) i k| := by
                refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul, abs_of_nonneg (hw0 i)]
            _ = ∑ i, w i * ∑ k, |(A - B) i k| := by
                rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ ∑ i, w i * (lam * d) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i)
          exact (row_le_rowDist A B i).trans hsens
      _ = (1 - d / 2) * (lam * d) := by rw [← Finset.sum_mul, hwsum]
  -- second term (27)
  have hsum_sub : ∀ x : Fin n → ℝ, IsProbRow x → ∑ i, (x - w) i = d / 2 := by
    intro x hx; simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx.2, hwsum]; ring
  have h2 : l1norm (vecMul (μ - w) A - vecMul (ν - w) B) ≤ 2 * (d / 2) * (1 - a) :=
    cross_term hA hB ha (fun i => by simp [hw]) (fun i => by simp [hw])
      (hsum_sub μ hμ) (hsum_sub ν hν)
  rw [hsplit]
  calc _ ≤ _ := hl1_add _ _
    _ ≤ (1 - d / 2) * (lam * d) + 2 * (d / 2) * (1 - a) := add_le_add h1 h2
    _ = (1 - a + lam * (1 - d / 2)) * d := by ring

lemma l1_nonneg (v : Fin n → ℝ) : 0 ≤ l1norm v := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1_prob_le_two {μ ν : Fin n → ℝ} (hμ : IsProbRow μ) (hν : IsProbRow ν) :
    l1norm (μ - ν) ≤ 2 := by
  calc l1norm (μ - ν) ≤ ∑ i, (μ i + ν i) := Finset.sum_le_sum fun i _ => by
        simp only [Pi.sub_apply]
        rw [abs_le]; constructor <;> linarith [hμ.1 i, hν.1 i]
    _ = 2 := by rw [Finset.sum_add_distrib, hμ.2, hν.2]; norm_num

lemma eq_of_l1_eq_zero {μ ν : Fin n → ℝ} (h : l1norm (μ - ν) = 0) : μ = ν := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg ((μ - ν) i)).1 h i
    (Finset.mem_univ _)
  simp only [Pi.sub_apply, abs_eq_zero, sub_eq_zero] at this
  exact this

lemma dist_le_l1 (x y : Fin n → ℝ) : dist x y ≤ l1norm (x - y) := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (l1_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i => |(x - y) i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ i)

lemma l1_le_card_dist (x y : Fin n → ℝ) : l1norm (x - y) ≤ n * dist x y := by
  rw [dist_eq_norm]
  calc l1norm (x - y) ≤ ∑ _i : Fin n, ‖x - y‖ := Finset.sum_le_sum fun i _ => by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - y) i
    _ = n * ‖x - y‖ := by simp

lemma overlap_le_one {p q : Fin n → ℝ} (hp : IsProbRow p) : overlap p q ≤ 1 := by
  unfold overlap; rw [← hp.2]; exact Finset.sum_le_sum fun i _ => min_le_left _ _

lemma vecMul_prob {μ : Fin n → ℝ} {A : Mat n} (hμ : IsProbRow μ) (hA : IsStochastic A) :
    IsProbRow (vecMul μ A) := by
  refine ⟨fun j => by
    simp only [vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (hA.1 i j), ?_⟩
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hA.2, mul_one, hμ.2]

lemma mul_stochastic {A B : Mat n} (hA : IsStochastic A) (hB : IsStochastic B) :
    IsStochastic (A * B) := by
  refine ⟨fun i j => by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j), fun i => ?_⟩
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hB.2, mul_one, hA.2]

lemma list_prod_stochastic : ∀ (Ls : List (Mat n)), (∀ A ∈ Ls, IsStochastic A) →
    IsStochastic Ls.prod
  | [], _ => ⟨fun i j => by simp only [List.prod_nil, Matrix.one_apply]; split_ifs <;> norm_num,
      fun i => by simp [Matrix.one_apply]⟩
  | A :: Ls, h => by
    rw [List.prod_cons]
    exact mul_stochastic (h A (by simp))
      (list_prod_stochastic Ls fun B hB => h B (List.mem_cons_of_mem _ hB))

section chain

variable (P : (Fin n → ℝ) → Mat n) (hP : ∀ μ, IsProbRow μ → IsStochastic (P μ))

include hP

lemma iterate_prob {μ : Fin n → ℝ} (hμ : IsProbRow μ) (k : ℕ) :
    IsProbRow ((chainMap P)^[k] μ) := by
  induction k with
  | zero => exact hμ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact vecMul_prob ih (hP _ ih)

lemma prodSeq_stochastic {μ : Fin n → ℝ} (hμ : IsProbRow μ) (L : ℕ) :
    IsStochastic (prodSeq P L μ) := by
  apply list_prod_stochastic
  intro A hA
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hA
  exact hP _ (iterate_prob P hP hμ t)

omit hP in

lemma prodSeq_succ (L : ℕ) (μ : Fin n → ℝ) :
    prodSeq P (L + 1) μ = P μ * prodSeq P L (chainMap P μ) := by
  unfold prodSeq
  rw [List.ofFn_succ, List.prod_cons]
  simp only [Fin.val_succ, Function.iterate_succ_apply]
  rfl

omit hP in

/-- (4): `T^L(μ) = μ Q^{(L)}_μ`. -/
lemma iterate_eq_vecMul (L : ℕ) : ∀ μ : Fin n → ℝ, (chainMap P)^[L] μ = vecMul μ (prodSeq P L μ) := by
  induction L with
  | zero => intro μ; simp [prodSeq]
  | succ L ih =>
    intro μ
    rw [Function.iterate_succ_apply, ih, prodSeq_succ, chainMap, Matrix.vecMul_vecMul]

end chain

/-- **Corollary 1, strict case.** If every two rows of any two `L`-step nonlinear products have
common mass at least `b`, and `d_r(Q^{(L)}_μ, Q^{(L)}_ν) ≤ ℓ ‖μ - ν‖₁` with `0 ≤ ℓ < b`, then the
chain has a unique invariant distribution `π` and `‖T^k(μ) - π‖₁ ≤ 2(1 - b + ℓ)^⌊k/L⌋` (33). -/
theorem cor1_strict (hn : 2 ≤ n) (P : (Fin n → ℝ) → Mat n)
    (hP : ∀ μ, IsProbRow μ → IsStochastic (P μ)) (L : ℕ) (b ℓ : ℝ)
    (hov : ∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      b ≤ overlap (prodSeq P L μ i) (prodSeq P L ν j))
    (hsens : ∀ μ ν, IsProbRow μ → IsProbRow ν →
      rowDist (prodSeq P L μ) (prodSeq P L ν) ≤ ℓ * l1norm (μ - ν))
    (hℓ0 : 0 ≤ ℓ) (hℓb : ℓ < b) :
    ∃ π, IsProbRow π ∧ chainMap P π = π ∧
      (∀ π', IsProbRow π' → chainMap P π' = π' → π' = π) ∧
      ∀ μ, IsProbRow μ → ∀ k : ℕ, l1norm ((chainMap P)^[k] μ - π) ≤ 2 * (1 - b + ℓ) ^ (k / L) := by
  set T := chainMap P with hT
  set G := T^[L] with hG
  set ρ := 1 - b + ℓ with hρ
  -- a reference probability row
  set μ0 : Fin n → ℝ := fun i => if i = ⟨0, by omega⟩ then 1 else 0 with hμ0
  have hμ0p : IsProbRow μ0 := ⟨fun i => by simp only [hμ0]; split_ifs <;> norm_num, by simp [hμ0]⟩
  have hb1 : b ≤ 1 := by
    have := hov μ0 μ0 hμ0p hμ0p ⟨0, by omega⟩ ⟨0, by omega⟩
    exact this.trans (overlap_le_one ⟨fun j => (prodSeq_stochastic P hP hμ0p L).1 _ j,
      (prodSeq_stochastic P hP hμ0p L).2 _⟩)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hGp : ∀ μ, IsProbRow μ → IsProbRow (G μ) := fun μ hμ => iterate_prob P hP hμ L
  -- contraction of `T^L`
  have hcon : ∀ μ ν, IsProbRow μ → IsProbRow ν → l1norm (G μ - G ν) ≤ ρ * l1norm (μ - ν) := by
    intro μ ν hμ hν
    rw [hG, hT, iterate_eq_vecMul, iterate_eq_vecMul]
    have := block_estimate hμ hν (prodSeq_stochastic P hP hμ L) (prodSeq_stochastic P hP hν L)
      (hov μ ν hμ hν) (hsens μ ν hμ hν)
    have hd := l1_nonneg (μ - ν)
    refine this.trans ?_
    rw [hρ]; nlinarith [mul_nonneg hℓ0 (mul_nonneg hd hd)]
  have hGm : ∀ m μ, IsProbRow μ → IsProbRow (G^[m] μ) := by
    intro m; induction m with
    | zero => intro μ h; exact h
    | succ m ih => intro μ h; rw [Function.iterate_succ_apply']; exact hGp _ (ih μ h)
  have hconm : ∀ m μ ν, IsProbRow μ → IsProbRow ν →
      l1norm (G^[m] μ - G^[m] ν) ≤ ρ ^ m * l1norm (μ - ν) := by
    intro m; induction m with
    | zero => intro μ ν _ _; simp
    | succ m ih =>
      intro μ ν hμ hν
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
      calc _ ≤ ρ * l1norm (G^[m] μ - G^[m] ν) := hcon _ _ (hGm m μ hμ) (hGm m ν hν)
        _ ≤ ρ * (ρ ^ m * l1norm (μ - ν)) := mul_le_mul_of_nonneg_left (ih μ ν hμ hν) hρ0
        _ = _ := by ring
  -- the fixed point of `T^L`
  set x : ℕ → (Fin n → ℝ) := fun m => G^[m] μ0 with hx
  have hxc : CauchySeq x := by
    refine cauchySeq_of_le_geometric ρ 2 hρ1 fun m => ?_
    refine (dist_le_l1 _ _).trans ?_
    simp only [hx]
    rw [Function.iterate_succ_apply]
    calc _ ≤ ρ ^ m * l1norm (μ0 - G μ0) := hconm m _ _ hμ0p (hGp _ hμ0p)
      _ ≤ ρ ^ m * 2 := mul_le_mul_of_nonneg_left (l1_prob_le_two hμ0p (hGp _ hμ0p))
          (pow_nonneg hρ0 m)
      _ = 2 * ρ ^ m := by ring
  obtain ⟨π, hπlim⟩ := cauchySeq_tendsto_of_complete hxc
  have hxp : ∀ m, IsProbRow (x m) := fun m => hGm m μ0 hμ0p
  have hπp : IsProbRow π := by
    refine ⟨fun i => ?_, ?_⟩
    · exact ge_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hπlim)
        fun m => (hxp m).1 i
    · have ht : Filter.Tendsto (fun m => ∑ i, x m i) Filter.atTop (nhds (∑ i, π i)) :=
        tendsto_finsetSum _ fun i _ => (continuous_apply i).continuousAt.tendsto.comp hπlim
      have hc : (fun m => ∑ i, x m i) = fun _ => (1 : ℝ) := funext fun m => (hxp m).2
      rw [hc] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
  have hGπ : G π = π := by
    have h1 : Filter.Tendsto (fun m => x (m + 1)) Filter.atTop (nhds π) :=
      hπlim.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun m => x (m + 1)) Filter.atTop (nhds (G π)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hd0 : Filter.Tendsto (fun m => dist (x m) π) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.1 hπlim
      refine squeeze_zero (fun m => dist_nonneg) (fun m => ?_)
        (by simpa using hd0.const_mul (ρ * n))
      simp only [hx]
      rw [Function.iterate_succ_apply']
      calc dist (G (G^[m] μ0)) (G π) ≤ l1norm (G (G^[m] μ0) - G π) := dist_le_l1 _ _
        _ ≤ ρ * l1norm (G^[m] μ0 - π) := hcon _ _ (hxp m) hπp
        _ ≤ ρ * (n * dist (G^[m] μ0) π) :=
            mul_le_mul_of_nonneg_left (l1_le_card_dist _ _) hρ0
        _ = ρ * n * dist (x m) π := by simp only [hx]; ring
    exact tendsto_nhds_unique h2 h1
  -- uniqueness of fixed points of `T^L`
  have huniqG : ∀ p, IsProbRow p → G p = p → p = π := by
    intro p hp hGp'
    have h := hcon p π hp hπp
    rw [hGp', hGπ] at h
    have h0 := l1_nonneg (p - π)
    apply eq_of_l1_eq_zero
    nlinarith
  have hTp : IsProbRow (T π) := vecMul_prob hπp (hP π hπp)
  have hTπ : T π = π := by
    apply huniqG _ hTp
    rw [hG, ← Function.iterate_succ_apply T L π, Function.iterate_succ_apply' T L π, ← hG, hGπ]
  refine ⟨π, hπp, hTπ, fun p hp hTp' => huniqG p hp ?_, fun μ hμ k => ?_⟩
  · rw [hG]; exact Function.iterate_fixed hTp' L
  · have hk : k = L * (k / L) + k % L := (Nat.div_add_mod k L).symm
    have hξ := iterate_prob P hP hμ (k % L)
    have hπm : G^[k / L] π = π := Function.iterate_fixed hGπ _
    calc l1norm (T^[k] μ - π)
        = l1norm (G^[k / L] (T^[k % L] μ) - G^[k / L] π) := by
          rw [hπm, hG, ← Function.iterate_mul, ← Function.iterate_add_apply, ← hk]
      _ ≤ ρ ^ (k / L) * l1norm (T^[k % L] μ - π) := hconm _ _ _ hξ hπp
      _ ≤ ρ ^ (k / L) * 2 :=
          mul_le_mul_of_nonneg_left (l1_prob_le_two hξ hπp) (pow_nonneg hρ0 _)
      _ = 2 * ρ ^ (k / L) := by ring

lemma continuous_ofFn_prod (m : ℕ) : Continuous fun As : Fin m → Mat n => (List.ofFn As).prod := by
  simp_rw [List.ofFn_eq_map]
  exact continuous_list_prod _ fun t _ => continuous_apply t

/-- **Lemma 2.** If `μ ↦ P_μ` is continuous on the distributions and its image `K_P` is
cross-Sarymsakov, then the cross overlap of `H = n - 1` step products is uniformly positive:
`α_H(K_P) > 0`, and hence `α⋆_H > 0` (23). -/
theorem lemma2 (hn : 2 ≤ n) (P : (Fin n → ℝ) → Mat n)
    (hcont : ContinuousOn P {μ | IsProbRow μ})
    (hK : IsCrossSarymsakov (P '' {μ | IsProbRow μ})) :
    ∃ a > 0,
      (∀ As Bs : Fin (n - 1) → Mat n, (∀ t, As t ∈ P '' {μ | IsProbRow μ}) →
        (∀ t, Bs t ∈ P '' {μ | IsProbRow μ}) →
        ∀ i j, a ≤ overlap ((List.ofFn As).prod i) ((List.ofFn Bs).prod j)) ∧
      ∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
        a ≤ overlap (prodSeq P (n - 1) μ i) (prodSeq P (n - 1) ν j) := by
  set S : Set (Fin n → ℝ) := {μ | IsProbRow μ} with hSdef
  set KP := P '' S with hKP
  have hS : IsCompact S := isCompact_stdSimplex ℝ (Fin n)
  have hKc : IsCompact KP := hS.image_of_continuousOn hcont
  set D := (Set.univ.pi fun _ : Fin (n - 1) => KP) ×ˢ (Set.univ.pi fun _ : Fin (n - 1) => KP)
    with hD
  have hDc : IsCompact D := (isCompact_univ_pi fun _ => hKc).prod (isCompact_univ_pi fun _ => hKc)
  obtain ⟨A0, hA0⟩ := hK.1
  have hDne : D.Nonempty := ⟨((fun _ => A0), fun _ => A0), by simp [hD, hA0]⟩
  have hstoch : ∀ A ∈ KP, IsStochastic A := hK.2.1
  -- products of members of `K_P` are entrywise nonnegative
  have hprod_nn : ∀ As : Fin (n - 1) → Mat n, (∀ t, As t ∈ KP) → ∀ i l,
      0 ≤ (List.ofFn As).prod i l := by
    intro As hAs
    apply prod_nonneg
    intro A hA
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hA
    exact (hstoch _ (hAs t)).1
  have hpos : ∀ i j, ∃ v > 0, ∀ p ∈ D,
      v ≤ overlap ((List.ofFn p.1).prod i) ((List.ofFn p.2).prod j) := by
    intro i j
    have hcf : ContinuousOn
        (fun p : (Fin (n - 1) → Mat n) × (Fin (n - 1) → Mat n) =>
          overlap ((List.ofFn p.1).prod i) ((List.ofFn p.2).prod j)) D := by
      apply Continuous.continuousOn
      unfold overlap
      refine continuous_finsetSum _ fun l _ => Continuous.min ?_ ?_
      · exact (continuous_apply l).comp ((continuous_apply i).comp
          ((continuous_ofFn_prod (n - 1)).comp continuous_fst))
      · exact (continuous_apply l).comp ((continuous_apply j).comp
          ((continuous_ofFn_prod (n - 1)).comp continuous_snd))
    obtain ⟨p0, hp0, hmin⟩ := hDc.exists_isMinOn hDne hcf
    refine ⟨overlap ((List.ofFn p0.1).prod i) ((List.ofFn p0.2).prod j), ?_, fun p hp => hmin hp⟩
    have h1 : ∀ t, p0.1 t ∈ KP := fun t => (Set.mem_univ_pi.1 (Set.mem_prod.1 hp0).1) t
    have h2 : ∀ t, p0.2 t ∈ KP := fun t => (Set.mem_univ_pi.1 (Set.mem_prod.1 hp0).2) t
    obtain ⟨l, hl1, hl2⟩ := lemma1 hn KP hK p0.1 p0.2 h1 h2 i j
    unfold overlap
    refine lt_of_lt_of_le (lt_min hl1 hl2) ?_
    exact Finset.single_le_sum (f := fun l => min ((List.ofFn p0.1).prod i l)
      ((List.ofFn p0.2).prod j l))
      (fun l _ => le_min (hprod_nn _ h1 i l) (hprod_nn _ h2 j l)) (Finset.mem_univ l)
  choose v hv0 hv using hpos
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := Finset.univ_nonempty_iff.2
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  set a := Finset.univ.inf' hne fun q : Fin n × Fin n => v q.1 q.2 with ha
  have ha0 : 0 < a := (Finset.lt_inf'_iff hne).2 fun q _ => hv0 q.1 q.2
  have hle : ∀ i j, a ≤ v i j := fun i j =>
    Finset.inf'_le (fun q : Fin n × Fin n => v q.1 q.2) (Finset.mem_univ (i, j))
  have hAll : ∀ As Bs : Fin (n - 1) → Mat n, (∀ t, As t ∈ KP) → (∀ t, Bs t ∈ KP) →
      ∀ i j, a ≤ overlap ((List.ofFn As).prod i) ((List.ofFn Bs).prod j) := fun As Bs hA hB i j =>
    (hle i j).trans (hv i j (As, Bs) (Set.mem_prod.2 ⟨Set.mem_univ_pi.2 hA, Set.mem_univ_pi.2 hB⟩))
  refine ⟨a, ha0, hAll, fun μ ν hμ hν i j => ?_⟩
  have hiter : ∀ μ, IsProbRow μ → ∀ t, IsProbRow ((chainMap P)^[t] μ) := by
    intro μ hμ t
    induction t with
    | zero => exact hμ
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact vecMul_prob ih (hstoch _ ⟨_, ih, rfl⟩)
  exact hAll _ _ (fun t => ⟨_, hiter μ hμ t, rfl⟩) (fun t => ⟨_, hiter ν hν t, rfl⟩) i j

lemma ex3_input {μ : Fin 3 → ℝ} (h : IsProbRow μ) : 0 ≤ μ 2 * (1 - μ 1) ∧ μ 2 * (1 - μ 1) ≤ 1 := by
  have hs := probRow3 h
  have h0 := h.1 0; have h1 := h.1 1; have h2 := h.1 2
  constructor <;> nlinarith

lemma ex3_map_prob {μ : Fin 3 → ℝ} (h : IsProbRow μ) : IsProbRow (chainMap ex3Chain μ) := by
  obtain ⟨u0, u1⟩ := ex3_input h
  have hs := probRow3 h
  have h0 := h.1 0; have h1 := h.1 1; have h2 := h.1 2
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [chainMap, ex3Chain, ex3Mat, vecMul, dotProduct, Fin.sum_univ_three] <;>
      nlinarith
  · simp [chainMap, ex3Chain, ex3Mat, vecMul, dotProduct, Fin.sum_univ_three]
    linear_combination (9 / 10 + 1 / 10 : ℝ) * hs - (9 / 10 + 1 / 10 - 1 : ℝ) * hs

/-- Example 3: every two rows of any two two-step nonlinear products `Q^{(2)}_μ`, `Q^{(2)}_ν`
have common mass at least `βa = 9/100`, so `α₂⋆ ≥ 9/100`. -/
theorem ex3_alpha2 (μ ν : Fin 3 → ℝ) (hμ : IsProbRow μ) (hν : IsProbRow ν) (i j : Fin 3) :
    9 / 100 ≤ overlap (prodSeq ex3Chain 2 μ i) (prodSeq ex3Chain 2 ν j) := by
  have hq : ∀ μ : Fin 3 → ℝ, IsProbRow μ → prodSeq ex3Chain 2 μ =
      ex3Mat (μ 2 * (1 - μ 1)) * ex3Mat (chainMap ex3Chain μ 2 * (1 - chainMap ex3Chain μ 1)) := by
    intro μ _
    simp [prodSeq, List.ofFn_succ, ex3Chain]
  have hnn : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → ∀ i k,
      0 ≤ (ex3Mat u * ex3Mat v) i k ∧ (k = 0 → 9 / 100 ≤ (ex3Mat u * ex3Mat v) i k) := by
    intro u v hu0 hu1 hv0 hv1 i k
    rw [ex3_prod]
    fin_cases i <;> fin_cases k <;> simp <;> (try norm_num) <;> nlinarith [mul_nonneg hu0 (sub_nonneg.2 hv1)]
  obtain ⟨a0, a1⟩ := ex3_input hμ
  obtain ⟨b0, b1⟩ := ex3_input (ex3_map_prob hμ)
  obtain ⟨c0, c1⟩ := ex3_input hν
  obtain ⟨d0, d1⟩ := ex3_input (ex3_map_prob hν)
  have h1 := hnn _ _ a0 a1 b0 b1
  have h2 := hnn _ _ c0 c1 d0 d1
  rw [hq μ hμ, hq ν hν]
  unfold overlap
  rw [Fin.sum_univ_three]
  have e0 := le_min ((h1 i 0).2 rfl) ((h2 j 0).2 rfl)
  have e1 := le_min (h1 i 1).1 (h2 j 1).1
  have e2 := le_min (h1 i 2).1 (h2 j 2).1
  linarith

/-- Section III-D: a continuous chain with complete support, a cross-Sarymsakov image and
`α₁⋆ ≥ 3/16` that nevertheless has three distinct invariant distributions, so continuity and the
cross-Sarymsakov condition alone do not imply ergodicity. -/
theorem secD_nonergodic_arch :
    (∀ μ, IsProbRow μ → IsStochastic (secDChain μ) ∧ ∀ i j, 3 / 32 ≤ secDChain μ i j) ∧
    Continuous secDChain ∧
    IsCrossSarymsakov (secDChain '' {μ | IsProbRow μ}) ∧
    (∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      3 / 16 ≤ overlap (secDChain μ i) (secDChain ν j)) ∧
    (IsProbRow ![1 / 4, 3 / 4] ∧ chainMap secDChain ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4]) ∧
    (IsProbRow ![1 / 2, 1 / 2] ∧ chainMap secDChain ![1 / 2, 1 / 2] = ![1 / 2, 1 / 2]) ∧
    (IsProbRow ![3 / 4, 1 / 4] ∧ chainMap secDChain ![3 / 4, 1 / 4] = ![3 / 4, 1 / 4]) ∧
    (![1 / 4, 3 / 4] : Fin 2 → ℝ) ≠ ![1 / 2, 1 / 2] ∧ (![1 / 4, 3 / 4] : Fin 2 → ℝ) ≠ ![3 / 4, 1 / 4] ∧
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) ≠ ![3 / 4, 1 / 4] := by
  obtain ⟨hs, hc, hov⟩ := secD_overlap
  have hu : IsProbRow (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  refine ⟨hs, hc, ?_, hov, secD_three_invariant⟩
  refine positive_family_cross _ ⟨_, ⟨_, hu, rfl⟩⟩ ?_ ?_
  · rintro A ⟨μ, hμ, rfl⟩; exact (hs μ hμ).1
  · rintro A ⟨μ, hμ, rfl⟩ i j; exact lt_of_lt_of_le (by norm_num) ((hs μ hμ).2 i j)

end Hsu2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Hsu2026 in
theorem solution :
    (∀ μ, IsProbRow μ → IsStochastic (secDChain μ) ∧ ∀ i j, 3 / 32 ≤ secDChain μ i j) ∧
    Continuous secDChain ∧
    IsCrossSarymsakov (secDChain '' {μ | IsProbRow μ}) ∧
    (∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      3 / 16 ≤ overlap (secDChain μ i) (secDChain ν j)) ∧
    (IsProbRow ![1 / 4, 3 / 4] ∧ chainMap secDChain ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4]) ∧
    (IsProbRow ![1 / 2, 1 / 2] ∧ chainMap secDChain ![1 / 2, 1 / 2] = ![1 / 2, 1 / 2]) ∧
    (IsProbRow ![3 / 4, 1 / 4] ∧ chainMap secDChain ![3 / 4, 1 / 4] = ![3 / 4, 1 / 4]) ∧
    (![1 / 4, 3 / 4] : Fin 2 → ℝ) ≠ ![1 / 2, 1 / 2] ∧ (![1 / 4, 3 / 4] : Fin 2 → ℝ) ≠ ![3 / 4, 1 / 4] ∧
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) ≠ ![3 / 4, 1 / 4] := by
  apply Hsu2026.secD_nonergodic_arch <;> assumption
