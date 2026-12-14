-- Prove2me | solution 1 for EPRPhase.claim_4_lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:41:29.901667+00:00
-- url     : https://prove2.me/submissions/858c98cc-d265-49b7-8b78-806995bcc2b7

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

open EPRPhase

namespace P2M_a9e92c16

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eigDesc_zero_eq (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (h : 0 < Fintype.card ι) :
    eigDesc A 0 = hA.eigenvalues₀ ⟨0, h⟩ := by
  unfold eigDesc
  have h1 := hA.sort_roots_charpoly_eq_eigenvalues₀
  have hre : A.charpoly.roots.map (RCLike.re : ℝ → ℝ) = A.charpoly.roots := by
    conv_rhs => rw [← Multiset.map_id A.charpoly.roots]
    rfl
  rw [hre] at h1
  have h2 : (A.charpoly.roots.sort (· ≥ ·)).getD 0 0 = (List.ofFn hA.eigenvalues₀).getD 0 0 := by
    rw [← h1]
  rw [h2]
  simp [List.getD_eq_getElem?_getD, h]

lemma eig_le_eigDesc (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ eigDesc A 0 := by
  have h : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [eigDesc_zero_eq A hA h]
  unfold Matrix.IsHermitian.eigenvalues
  apply hA.eigenvalues₀_antitone
  exact Nat.zero_le _

lemma exists_eig_eq_eigDesc (A : Matrix ι ι ℝ) (hA : A.IsHermitian) [Nonempty ι] :
    ∃ i, hA.eigenvalues i = eigDesc A 0 := by
  have h : 0 < Fintype.card ι := Fintype.card_pos
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨0, h⟩, ?_⟩
  rw [eigDesc_zero_eq A hA h]
  unfold Matrix.IsHermitian.eigenvalues
  simp

lemma psd_sub (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (c : ℝ)
    (hc : ∀ i, hA.eigenvalues i ≤ c) : (c • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
  have h1 : c • (1 : Matrix ι ι ℝ) - A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (diagonal (fun i => c - hA.eigenvalues i)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary), ← map_smul, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h1, Unitary.conjStarAlgAut_apply]
  have hd : (diagonal (fun i => c - hA.eigenvalues i)).PosSemidef :=
    PosSemidef.diagonal (fun i => by simpa using hc i)
  have := hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  simpa [Matrix.star_eq_conjTranspose] using this

lemma quad_form (A : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    star v ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - A) *ᵥ v) = c * (v ⬝ᵥ v) - v ⬝ᵥ (A *ᵥ v) := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, star_trivial, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]

/-- For a symmetric entrywise-nonnegative matrix, the entrywise absolute value of a top
eigenvector is again a top eigenvector. -/
lemma abs_eigvec (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j)
    (x : ι → ℝ) (hx : A *ᵥ x = eigDesc A 0 • x) :
    A *ᵥ (fun i => |x i|) = eigDesc A 0 • (fun i => |x i|) := by
  set c := eigDesc A 0
  have hB := psd_sub A hA c (eig_le_eigDesc A hA)
  set y : ι → ℝ := fun i => |x i|
  have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
    simp only [dotProduct, y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq, ← sq, sq_abs]
  have hle : x ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ (A *ᵥ y) := by
    simp only [dotProduct, mulVec, y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc x i * (A i j * x j) ≤ |x i * (A i j * x j)| := le_abs_self _
      _ = |x i| * (A i j * |x j|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hnn i j)]
  have hx0 : star x ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - A) *ᵥ x) = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hx, sub_self, dotProduct_zero]
  have hy0 : star y ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - A) *ᵥ y) = 0 := by
    apply le_antisymm
    · rw [quad_form, hyy]
      rw [quad_form] at hx0
      linarith
    · exact hB.dotProduct_mulVec_nonneg y
  have h3 := (hB.dotProduct_mulVec_zero_iff y).mp hy0
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h3
  exact h3.symm

end Spectral

/-! ## Token graph combinatorics -/

/-- Adjacency in the token graph: move one token along an edge of `G`. -/
lemma tokenGraph_adj_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (v w : KSet V k) :
    (tokenGraph G k).Adj v w ↔
      ∃ a ∈ v.1, ∃ b, b ∉ v.1 ∧ G.Adj a b ∧ w.1 = insert b (v.1.erase a) := by
  unfold tokenGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h⟩
    have h' : ∃ a b, symmDiff v.1 w.1 = {a, b} ∧ a ∈ v.1 ∧ b ∈ w.1 ∧ G.Adj a b := by
      rcases h with h | ⟨a, b, hab, ha, hb, hadj⟩
      · exact h
      · exact ⟨b, a, by rw [symmDiff_comm, hab, Finset.pair_comm], hb, ha, hadj.symm⟩
    obtain ⟨a, b, hab, ha, hb, hadj⟩ := h'
    have hmem : ∀ x, x ∈ symmDiff v.1 w.1 ↔ x = a ∨ x = b := by
      intro x
      rw [hab]
      simp
    have haw : a ∉ w.1 := by
      intro haw
      have := (hmem a).2 (Or.inl rfl)
      rw [Finset.mem_symmDiff] at this
      tauto
    have hbv : b ∉ v.1 := by
      intro hbv
      have := (hmem b).2 (Or.inr rfl)
      rw [Finset.mem_symmDiff] at this
      tauto
    refine ⟨a, ha, b, hbv, hadj, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxv : x ∈ v.1
      · right
        refine ⟨?_, hxv⟩
        rintro rfl
        exact haw hx
      · left
        have h1 : x ∈ symmDiff v.1 w.1 := by
          rw [Finset.mem_symmDiff]
          exact Or.inr ⟨hx, hxv⟩
        rcases (hmem x).1 h1 with rfl | rfl
        · exact absurd ha hxv
        · rfl
    · rintro (rfl | ⟨hxa, hxv⟩)
      · exact hb
      · by_contra hxw
        have h1 : x ∈ symmDiff v.1 w.1 := by
          rw [Finset.mem_symmDiff]
          exact Or.inl ⟨hxv, hxw⟩
        rcases (hmem x).1 h1 with rfl | rfl
        · exact hxa rfl
        · exact hbv hxv
  · rintro ⟨a, ha, b, hb, hadj, hw⟩
    have hab : a ≠ b := by
      rintro rfl
      exact hb ha
    refine ⟨?_, Or.inl ⟨a, b, ?_, ha, ?_, hadj⟩⟩
    · intro hvw
      subst hvw
      have h2 := ha
      rw [hw] at h2
      simp [hab] at h2
    · rw [hw]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      by_cases hxa : x = a
      · subst hxa
        simp [ha, hab]
      · by_cases hxb : x = b
        · subst hxb
          simp [hb, hxa]
        · simp [hxa, hxb]
    · rw [hw]
      exact Finset.mem_insert_self _ _

lemma card_move {V : Type*} [DecidableEq V] (s : Finset V) (a b : V) (ha : a ∈ s) (hb : b ∉ s) :
    (insert b (s.erase a)).card = s.card := by
  have hb' : b ∉ s.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem ha]
  have : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

/-- Move the token at `a` to the free vertex `b`. -/
def mv {L k : ℕ} (A : TokV L k) (a b : Fin L ⊕ Fin (L - 1)) (ha : a ∈ A.1) (hb : b ∉ A.1) :
    TokV L k :=
  ⟨insert b (A.1.erase a), by rw [card_move A.1 a b ha hb]; exact A.2⟩

lemma adj_mv {L k : ℕ} (A : TokV L k) (a b : Fin L ⊕ Fin (L - 1)) (ha : a ∈ A.1) (hb : b ∉ A.1)
    (hab : (KLL L).Adj a b) : (tokenGraph (KLL L) k).Adj A (mv A a b ha hb) :=
  (tokenGraph_adj_iff _ _ _ _).2 ⟨a, ha, b, hb, hab, rfl⟩

lemma KLL_adj_iff {L : ℕ} (x y : Fin L ⊕ Fin (L - 1)) :
    (KLL L).Adj x y ↔ x.isLeft ≠ y.isLeft := by
  rw [completeBipartiteGraph_adj]
  rcases x with x | x <;> rcases y with y | y <;> simp

/-- A property closed under adjacency is closed under arbitrary token moves. -/
lemma exch {L k : ℕ} (hL : 2 ≤ L) (P : TokV L k → Prop)
    (hP : ∀ A B, P A → (tokenGraph (KLL L) k).Adj A B → P B)
    (A : TokV L k) (hA : P A) (a b : Fin L ⊕ Fin (L - 1)) (ha : a ∈ A.1) (hb : b ∉ A.1) :
    P (mv A a b ha hb) := by
  by_cases hab : (KLL L).Adj a b
  · exact hP _ _ hA (adj_mv A a b ha hb hab)
  · rw [KLL_adj_iff, not_not] at hab
    -- a vertex on the other side
    obtain ⟨c, hca⟩ : ∃ c : Fin L ⊕ Fin (L - 1), c.isLeft ≠ a.isLeft := by
      rcases a with x | x
      · exact ⟨Sum.inr ⟨0, by omega⟩, by simp⟩
      · exact ⟨Sum.inl ⟨0, by omega⟩, by simp⟩
    have hcb : c.isLeft ≠ b.isLeft := hab ▸ hca
    have hac : a ≠ c := fun h => hca (h ▸ rfl)
    have hbc : b ≠ c := fun h => hcb (h ▸ rfl)
    have hab' : a ≠ b := fun h => hb (h ▸ ha)
    by_cases hcA : c ∈ A.1
    · -- first move `c` to `b`, then `a` to `c`
      have hP1 := hP _ _ hA (adj_mv A c b hcA hb ((KLL_adj_iff _ _).2 hcb))
      have ha1 : a ∈ (mv A c b hcA hb).1 := by
        simp [mv, Finset.mem_insert, Finset.mem_erase, hac, ha]
      have hc1 : c ∉ (mv A c b hcA hb).1 := by
        simp [mv, Finset.mem_insert, Finset.mem_erase, hbc.symm]
      have hP2 := hP _ _ hP1 (adj_mv _ a c ha1 hc1 ((KLL_adj_iff _ _).2 (Ne.symm hca)))
      have heq : mv (mv A c b hcA hb) a c ha1 hc1 = mv A a b ha hb := by
        apply Subtype.ext
        simp only [mv]
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [hac, hab']
        · by_cases hxc : x = c
          · subst hxc; simp [hcA, hbc.symm, Ne.symm hac]
          · tauto
      rw [← heq]; exact hP2
    · -- first move `a` to `c`, then `c` to `b`
      have hP1 := hP _ _ hA (adj_mv A a c ha hcA ((KLL_adj_iff _ _).2 (Ne.symm hca)))
      have hc1 : c ∈ (mv A a c ha hcA).1 := by
        simp [mv]
      have hb1 : b ∉ (mv A a c ha hcA).1 := by
        simp [mv, Finset.mem_insert, Finset.mem_erase, hbc, hb]
      have hP2 := hP _ _ hP1 (adj_mv _ c b hc1 hb1 ((KLL_adj_iff _ _).2 hcb))
      have heq : mv (mv A a c ha hcA) c b hc1 hb1 = mv A a b ha hb := by
        apply Subtype.ext
        simp only [mv]
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hxc : x = c
        · subst hxc; simp [hbc.symm, hcA]
        · tauto
      rw [← heq]; exact hP2

/-- The token graph of `K_{L,L-1}` is connected: a property closed under adjacency and true at
one vertex is true everywhere. -/
lemma conn {L k : ℕ} (hL : 2 ≤ L) (P : TokV L k → Prop)
    (hP : ∀ A B, P A → (tokenGraph (KLL L) k).Adj A B → P B) :
    ∀ n : ℕ, ∀ A B : TokV L k, P A → (A.1 \ B.1).card = n → P B := by
  intro n
  induction n with
  | zero =>
    intro A B hA h
    have hsub : A.1 ⊆ B.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)
    have heq : A.1 = B.1 := Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2])
    have : A = B := Subtype.ext heq
    exact this ▸ hA
  | succ n ih =>
    intro A B hA h
    obtain ⟨a, haS⟩ : (A.1 \ B.1).Nonempty := Finset.card_pos.mp (by omega)
    have hBA : (B.1 \ A.1).card = n + 1 := by
      rw [← h]
      exact Finset.card_sdiff_eq_card_sdiff_iff.mpr (by rw [A.2, B.2])
    obtain ⟨b, hbS⟩ : (B.1 \ A.1).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at haS hbS
    apply ih (mv A a b haS.1 hbS.2) B (exch hL P hP A hA a b haS.1 hbS.2)
    have hset : (mv A a b haS.1 hbS.2).1 \ B.1 = (A.1 \ B.1).erase a := by
      ext x
      simp only [mv, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxa, hxA⟩, hxB⟩
        · exact absurd hbS.1 hxB
        · exact ⟨hxa, hxA, hxB⟩
      · rintro ⟨hxa, hxA, hxB⟩
        exact ⟨Or.inr ⟨hxa, hxA⟩, hxB⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_sdiff.2 haS), h]
    rfl

lemma conn' {L k : ℕ} (hL : 2 ≤ L) (P : TokV L k → Prop)
    (hP : ∀ A B, P A → (tokenGraph (KLL L) k).Adj A B → P B) (A : TokV L k) (hA : P A)
    (B : TokV L k) : P B :=
  conn hL P hP _ A B hA rfl

/-! ## The matrix `M_{k,L}` -/

lemma Mmat_adj (a : ℝ) (L k : ℕ) (A B : TokV L k) (h : (tokenGraph (KLL L) k).Adj A B) :
    Mmat a L k A B = 1 := by
  unfold Mmat
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h.ne,
    SimpleGraph.adjMatrix_apply, if_pos h]
  simp

lemma Mmat_nonneg (a : ℝ) (ha : 0 ≤ a) (L k : ℕ) (A B : TokV L k) : 0 ≤ Mmat a L k A B := by
  unfold Mmat
  rw [Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply]
  apply add_nonneg
  · rw [smul_eq_mul]
    apply mul_nonneg ha
    rw [Matrix.diagonal_apply]
    split_ifs <;> positivity
  · split_ifs <;> norm_num

lemma Mmat_herm (a : ℝ) (L k : ℕ) : (Mmat a L k).IsHermitian := by
  ext A B
  unfold Mmat
  simp only [conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
    SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
  by_cases h : A = B
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h' : (tokenGraph (KLL L) k).Adj A B
    · rw [if_pos h', if_pos h'.symm]
    · rw [if_neg h', if_neg (fun h'' => h' h''.symm)]

lemma prop_zero (a : ℝ) (ha : 0 ≤ a) (L k : ℕ) (y : TokV L k → ℝ) (hy : ∀ A, 0 ≤ y A) (c : ℝ)
    (hM : Mmat a L k *ᵥ y = c • y) (A B : TokV L k) (hA : y A = 0)
    (hAB : (tokenGraph (KLL L) k).Adj A B) : y B = 0 := by
  have h1 : (Mmat a L k *ᵥ y) A = 0 := by rw [hM]; simp [hA]
  rw [Matrix.mulVec, dotProduct] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun C _ => mul_nonneg (Mmat_nonneg a ha L k A C) (hy C))).mp h1 B (Finset.mem_univ _)
  rw [Mmat_adj _ _ _ _ _ hAB, one_mul] at h2
  exact h2

/-- A top eigenvector of `M_{k,L}` with a zero coordinate is zero. -/
lemma zero_of_zero (a : ℝ) (ha : 4 ≤ a) (L k : ℕ) (hL : 2 ≤ L) (x : TokV L k → ℝ)
    (hx : Mmat a L k *ᵥ x = eigDesc (Mmat a L k) 0 • x) (A0 : TokV L k) (h0 : x A0 = 0) :
    x = 0 := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have habs := abs_eigvec (Mmat a L k) (Mmat_herm a L k) (Mmat_nonneg a ha0 L k) x hx
  have key : ∀ B, |x B| = 0 :=
    conn' hL (fun A => |x A| = 0)
      (fun A B hA hAB => prop_zero a ha0 L k (fun i => |x i|) (fun i => abs_nonneg _) _ habs A B
        hA hAB) A0 (by simp [h0])
  funext B
  exact abs_eq_zero.mp (key B)

end P2M_a9e92c16

open P2M_a9e92c16

theorem solution (a : ℝ) (ha : 4 ≤ a) (L k : ℕ) (hL : 2 ≤ L) (hk1 : 1 ≤ k)
    (hk2 : k ≤ L - 1) :
    (Mmat a L k).charpoly.rootMultiplicity (eigDesc (Mmat a L k) 0) = 1 ∧
      ∃ v : TokV L k → ℝ, (∀ A, 0 < v A) ∧ Mmat a L k *ᵥ v = eigDesc (Mmat a L k) 0 • v := by
  have hH := Mmat_herm a L k
  have ha0 : (0 : ℝ) ≤ a := by linarith
  obtain ⟨A0⟩ : Nonempty (TokV L k) := by
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin L ⊕ Fin (L - 1)))) (n := k) (by simp; omega)
    exact ⟨⟨s, hs⟩⟩
  have : Nonempty (TokV L k) := ⟨A0⟩
  obtain ⟨i0, hi0⟩ := exists_eig_eq_eigDesc (Mmat a L k) hH
  have hev : ∀ i, Mmat a L k *ᵥ ⇑(hH.eigenvectorBasis i) =
      hH.eigenvalues i • ⇑(hH.eigenvectorBasis i) := hH.mulVec_eigenvectorBasis
  have hne : ∀ i, (⇑(hH.eigenvectorBasis i) : TokV L k → ℝ) ≠ 0 := fun i =>
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have hon := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal
  have huniq : ∀ j, hH.eigenvalues j = eigDesc (Mmat a L k) 0 → j = i0 := by
    intro j hj
    by_contra hji
    set x : TokV L k → ℝ := ⇑(hH.eigenvectorBasis i0) with hxdef
    set y : TokV L k → ℝ := ⇑(hH.eigenvectorBasis j) with hydef
    have hx : Mmat a L k *ᵥ x = eigDesc (Mmat a L k) 0 • x := by rw [hev i0, hi0]
    have hy : Mmat a L k *ᵥ y = eigDesc (Mmat a L k) 0 • y := by rw [hev j, hj]
    have hyp : y A0 ≠ 0 := fun h => hne j (zero_of_zero a ha L k hL y hy A0 h)
    set w : TokV L k → ℝ := y A0 • x - x A0 • y with hwdef
    have hw : Mmat a L k *ᵥ w = eigDesc (Mmat a L k) 0 • w := by
      rw [hwdef, mulVec_sub, mulVec_smul, mulVec_smul, hx, hy, smul_sub, smul_comm (y A0),
        smul_comm (x A0)]
    have hw0 : w A0 = 0 := by
      simp only [hwdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hw' := zero_of_zero a ha L k hL w hw A0 hw0
    have h1 : y A0 • x = x A0 • y := sub_eq_zero.mp hw'
    have hxx : x ⬝ᵥ x = 1 := by
      have := hon i0 i0
      rw [EuclideanSpace.inner_eq_star_dotProduct, if_pos rfl, star_trivial] at this
      exact this
    have hyx : y ⬝ᵥ x = 0 := by
      have := hon i0 j
      rw [EuclideanSpace.inner_eq_star_dotProduct, if_neg (Ne.symm hji), star_trivial] at this
      exact this
    have h2 := congrArg (fun z => z ⬝ᵥ x) h1
    simp only [smul_dotProduct, hxx, hyx, smul_eq_mul, mul_one, mul_zero] at h2
    exact hyp h2
  constructor
  · rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues, Multiset.count_map,
      ← Finset.filter_val, Finset.card_val]
    rw [Finset.card_eq_one]
    refine ⟨i0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · simp [hi0]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj
      exact huniq j (by simpa using hj.symm)
  · refine ⟨fun A => |(⇑(hH.eigenvectorBasis i0) : TokV L k → ℝ) A|, ?_, ?_⟩
    · intro A
      rcases (abs_nonneg ((⇑(hH.eigenvectorBasis i0) : TokV L k → ℝ) A)).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hne i0
        exact zero_of_zero a ha L k hL _ (by rw [hev i0, hi0]) A (abs_eq_zero.mp h.symm)
    · exact abs_eigvec _ hH (Mmat_nonneg a ha0 L k) _ (by rw [hev i0, hi0])
