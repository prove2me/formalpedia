-- Prove2me | solution 1 for Cao2026.thm12
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:53:56.02262+00:00
-- url     : https://prove2.me/submissions/8aeb2117-9c23-4a62-ba79-8e86aebf1ab4

import Theorems.hex_da.hex_54.Thm_Cao2026_thm31
import Theorems.hex_63.hex_9d.Thm_Cao2026_lemma32_spectrum
import Theorems.hex_9d.hex_8d.Thm_Cao2026_d5_ds
import Theorems.hex_9b.hex_f2.Thm_Cao2026_d5_trace

open Cao2026 Matrix Polynomial Finset

private def tailValue (x : ℝ) : Prop := x = 1 ∨ x = -1 ∨ (-70/100 ≤ x ∧ x ≤ -1/2)

private def pattern (s : Multiset ℝ) : Prop :=
  s.sum = 0 ∧ ∃ (b c : ℝ) (T : Multiset ℝ), s = b ::ₘ c ::ₘ T ∧
    70/100 < b ∧ b < 71/100 ∧ -42/100 < c ∧ c < -41/100 ∧ ∀ x ∈ T, tailValue x

private def witness (n : ℕ) : Prop := ∃ L ∈ RDIEP n, pattern (univ.val.map L)

private lemma start : witness 5 := by
  obtain ⟨L, hp, h0, ⟨hb, hb'⟩, ⟨hc, hc'⟩, ⟨hd, hd'⟩, ⟨he, he'⟩, _⟩ := lemma32_spectrum
  refine ⟨L, ⟨D5, d5_ds, hp⟩, ?_, L 1, L 2, {L 0, L 3, L 4}, ?_, hb, hb', hc, hc', ?_⟩
  · have ht := d5_trace
    rw [trace_eq_neg_charpoly_nextCoeff, hp, prod_X_sub_C_nextCoeff, neg_neg] at ht
    exact ht
  · rw [Fin.univ_val_map]
    change L 0 ::ₘ L 1 ::ₘ L 2 ::ₘ L 3 ::ₘ L 4 ::ₘ 0 = _
    rw [Multiset.cons_swap (L 0) (L 1), Multiset.cons_swap (L 0) (L 2)]
    rfl
  · intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl
    · exact .inl h0
    · exact .inr (.inr ⟨by linarith, by linarith⟩)
    · exact .inr (.inr ⟨by linarith, by linarith⟩)

private lemma append_block {n k : ℕ} (h : witness n) (E : Matrix (Fin k) (Fin k) ℝ)
    (hE : E ∈ doublyStochastic ℝ (Fin k)) (f : Fin k → ℝ)
    (ep : E.charpoly = ∏ i, (X - C (f i))) (hz : ∑ i, f i = 0) (hf : ∀ i, tailValue (f i)) :
    witness (n+k) := by
  obtain ⟨L, ⟨M, hM, hp⟩, hsum, b, c, T, he, hb, hb', hc, hc', ht⟩ := h
  let D := fromBlocks M 0 0 E
  have hd : D ∈ doublyStochastic ℝ _ := by
    rw [mem_doublyStochastic_iff_sum] at hM hE ⊢
    refine ⟨?_, ?_, ?_⟩
    · rintro (i|i) (j|j) <;> simp [D, hM.1, hE.1]
    · rintro (i|i) <;> simp [D, Fintype.sum_sum_type, hM.2.1, hE.2.1]
    · rintro (i|i) <;> simp [D, Fintype.sum_sum_type, hM.2.2, hE.2.2]
  let e := (finSumFinEquiv : Fin n ⊕ Fin k ≃ Fin (n+k))
  let g := Sum.elim L f
  have hd' : reindex e e D ∈ doublyStochastic ℝ _ := by
    rw [mem_doublyStochastic_iff_sum] at hd ⊢
    exact ⟨fun _ _ => hd.1 _ _, fun i => (e.symm.sum_comp (D (e.symm i))).trans (hd.2.1 _),
      fun j => (e.symm.sum_comp (fun i => D i (e.symm j))).trans (hd.2.2 _)⟩
  have gp : (∏ i, (X - C (g (e.symm i)))) = (∏ i, (X - C (L i))) * ∏ i, (X - C (f i)) := by
    rw [e.symm.prod_comp (fun i => X - C (g i)), Fintype.prod_sum_type]
    rfl
  refine ⟨g ∘ e.symm, ⟨reindex e e D, hd', ?_⟩, ?_⟩
  · rw [charpoly_reindex, show D = fromBlocks M 0 0 E from rfl, charpoly_fromBlocks_zero₁₂, hp, ep]
    exact gp.symm
  have hr (m : ℕ) (v : Fin m → ℝ) : (∏ i, (X - C (v i))).roots = univ.val.map v := by
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hg : univ.val.map (g ∘ e.symm) = univ.val.map L + univ.val.map f := by
    rw [← hr, ← hr, ← hr]
    simp only [Function.comp_apply, gp]
    rw [roots_mul (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  rw [hg]
  refine ⟨by rw [Multiset.sum_add, hsum, show (univ.val.map f).sum = 0 from hz, zero_add],
    b, c, T + univ.val.map f, by rw [he, Multiset.cons_add, Multiset.cons_add], hb, hb', hc, hc', ?_⟩
  intro x hx
  rcases Multiset.mem_add.mp hx with h|h
  · exact ht x h
  · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h
    exact hf i

private lemma plus_two {n : ℕ} (h : witness n) : witness (n+2) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  refine append_block h E ?_ ![1, -1] ?_ ?_ ?_
  · rw [mem_doublyStochastic_iff_sum]
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [E]
    · constructor <;> intro i <;> fin_cases i <;> simp [E, Fin.sum_univ_two]
  · rw [charpoly_fin_two]
    simp [E, Matrix.trace, Fin.sum_univ_two, Fin.prod_univ_two, det_fin_two]; ring
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [tailValue]

private lemma eight : witness 8 := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := of fun i j => if i = j then 0 else 1/2
  refine append_block start E ?_ ![1, -(1/2), -(1/2)] ?_ ?_ ?_
  · rw [mem_doublyStochastic_iff_sum]
    constructor
    · intro i j; simp [E]; split <;> norm_num
    · constructor <;> intro i <;> fin_cases i <;> simp +decide [E, Fin.sum_univ_succ] <;> norm_num
  · have ht : (1 : ℝ[X]) = 2 * C (1/2 : ℝ) := by
      rw [two_mul, ← map_add]; norm_num
    norm_num [Matrix.charpoly, det_fin_three, charmatrix_apply, diagonal_apply, E,
      Fin.prod_univ_succ, Fin.ext_iff]
    rw [ht]; ring
  · norm_num [Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num [tailValue]

private lemma construction (n : ℕ) (hn : n = 5 ∨ 7 ≤ n) : witness n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases hn with rfl | hn
    · exact start
    by_cases h8 : n = 8
    · subst n; exact eight
    have h := plus_two (ih (n-2) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h

private lemma fixed_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hs : M.IsSymm) (hm : (1 : ℝ) ::ₘ 1 ::ₘ 0 ≤ M.charpoly.roots) :
    ∃ v : ι → ℝ, M *ᵥ v = v ∧ (∃ k, v k = 0) ∧ ∃ l, v l ≠ 0 := by
  let h := isHermitian_iff_isSymm.mpr hs
  have hr : M.charpoly.roots = univ.val.map h.eigenvalues := by simpa using h.roots_charpoly_eq_eigenvalues
  rw [hr] at hm
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hm (by simp : (1 : ℝ) ∈ 1 ::ₘ 1 ::ₘ 0))
  rw [← insert_erase (mem_univ i), insert_val_of_notMem (notMem_erase _ _),
    Multiset.map_cons, hi, Multiset.cons_le_cons_iff] at hm
  obtain ⟨j, hj, hj'⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hm (by simp : (1 : ℝ) ∈ 1 ::ₘ 0))
  let u : ι → ℝ := ⇑(h.eigenvectorBasis i)
  let v : ι → ℝ := ⇑(h.eigenvectorBasis j)
  have nu : u ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)
  have nv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero j)
  have eu : M *ᵥ u = u := by simpa [hi, u] using h.mulVec_eigenvectorBasis i
  have ev : M *ᵥ v = v := by simpa [hj', v] using h.mulVec_eigenvectorBasis j
  have ho : u ⬝ᵥ v = 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      h.eigenvectorBasis.orthonormal.inner_eq_zero (mem_erase.mp hj).1
  obtain ⟨k, hk⟩ := Function.ne_iff.mp nu
  refine ⟨v k • u - u k • v, by rw [mulVec_sub, mulVec_smul, mulVec_smul, eu, ev],
    ⟨k, by simp [mul_comm]⟩, Function.ne_iff.mp ?_⟩
  intro he
  change v k • u - u k • v = (0 : ι → ℝ) at he
  have hz := congrArg (fun x => x ⬝ᵥ v) he
  simp only [sub_dotProduct, smul_dotProduct, ho, smul_eq_mul, mul_zero, zero_sub,
    zero_dotProduct, neg_eq_zero, mul_eq_zero, dotProduct_self_eq_zero] at hz
  exact nv (hz.resolve_left hk)

private lemma positive_fixed {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hs : M.IsSymm) (hn : ∀ i j, 0 ≤ M i j)
    (ht : ∀ x ∈ M.charpoly.roots, x ≤ 1) (v : ι → ℝ) (he : M *ᵥ v = v) :
    M *ᵥ (fun i => |v i|) = (fun i => |v i|) := by
  have pd : (1 - M).PosSemidef := by
    have h := isHermitian_iff_isSymm.mpr (isSymm_one.sub hs)
    apply h.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    let t := h.eigenvalues i
    let u : ι → ℝ := ⇑(h.eigenvectorBasis i)
    have nu : u ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)
    have eu : (1 - M) *ᵥ u = t • u := h.mulVec_eigenvectorBasis i
    rw [sub_mulVec, one_mulVec] at eu
    have hr : 1 - t ∈ M.charpoly.roots := by
      rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, ← M.charpoly_toLin',
        ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := u)
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, nu⟩
      change M *ᵥ u = (1 - t) • u
      rw [sub_smul, one_smul, ← eu, sub_sub_cancel]
    change 0 ≤ t
    linarith [ht _ hr]
  let u := fun i => |v i|
  have hu (i) : u i ≤ (M *ᵥ u) i := by
    change |v i| ≤ ∑ j, M i j * |v j|
    have e : ∑ j, M i j * v j = v i := congrFun he i
    rw [← e]
    simpa only [abs_mul, abs_of_nonneg (hn i _)] using
      (Finset.abs_sum_le_sum_abs (fun j => M i j * v j) univ)
  have hzero : star u ⬝ᵥ ((1 - M) *ᵥ u) = 0 := by
    apply le_antisymm _ (pd.dotProduct_mulVec_nonneg u)
    rw [star_trivial, sub_mulVec, one_mulVec]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr (hu i))
  have hz := (pd.dotProduct_mulVec_zero_iff u).mp hzero
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hz
  exact hz.symm

private lemma sum_bounds (s : Multiset ℝ) (l u : ℝ) (h : ∀ x ∈ s, l ≤ x ∧ x ≤ u) :
    s.card * l ≤ s.sum ∧ s.sum ≤ s.card * u := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    obtain ⟨hl, hu⟩ := h x (by simp)
    obtain ⟨a, b⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
    constructor <;> linarith

private lemma no_small_sum {b : ℝ} (hb : 70/100 < b) (hb' : b < 71/100)
    (s : Multiset ℝ) (hs : ∀ x ∈ s, x = -1 ∨ (-70/100 ≤ x ∧ x ≤ -41/100)) :
    b + s.sum ≠ 0 := by
  intro hz
  rcases lt_trichotomy s.card 1 with h | h | h
  · have := Multiset.card_eq_zero.mp (show s.card = 0 by omega)
    subst s; simp at hz; linarith
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp h
    simp at hz
    rcases hs x (by simp) with h | ⟨h, _⟩ <;> linarith
  · have hc : (2 : ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
    have hh := sum_bounds s (-1) (-41/100) (by
      intro x hx
      rcases hs x hx with h | ⟨h,h'⟩ <;> constructor <;> linarith)
    linarith [hh.2]

private lemma classify {s T : Multiset ℝ} {b c : ℝ} (hb : 70/100 < b) (hb' : b < 71/100)
    (hc : -42/100 < c) (hc' : c < -41/100) (hT : ∀ x ∈ T, tailValue x)
    (hin : b ∈ s) (hsub : s ≤ b ::ₘ c ::ₘ T) (hz : s.sum = 0)
    (hsimple : ¬ (1 : ℝ) ::ₘ 1 ::ₘ 0 ≤ s) :
    ∃ x y z : ℝ, s = 1 ::ₘ b ::ₘ x ::ₘ y ::ₘ z ::ₘ 0 ∧ x ≤ b ∧ y ≤ x ∧ z ≤ y ∧ -70/100 ≤ z := by
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hin
  rw [Multiset.cons_le_cons_iff] at hsub
  rw [Multiset.sum_cons] at hz
  have neg (x : ℝ) (hx : x ∈ r) (h1 : x ≠ 1) : x = -1 ∨ (-70/100 ≤ x ∧ x ≤ -41/100) := by
    rcases Multiset.mem_cons.mp (Multiset.mem_of_le hsub hx) with rfl|h
    · right; constructor <;> linarith
    rcases hT x h with h|h|⟨h,h'⟩
    · contradiction
    · exact Or.inl h
    · exact Or.inr ⟨h, by linarith⟩
  have one : 1 ∈ r := by
    by_contra h
    exact no_small_sum hb hb' r (fun x hx => neg x hx (by rintro rfl; contradiction)) hz
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem one
  have n1 : 1 ∉ u := by
    intro h
    apply hsimple
    exact (Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr h)).trans (Multiset.le_cons_self _ b)
  have hu (x : ℝ) (hx : x ∈ u) := neg x (Multiset.mem_cons_of_mem hx) (by rintro rfl; contradiction)
  rw [Multiset.sum_cons] at hz
  have nm : -1 ∉ u := by
    intro h
    obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem h
    rw [Multiset.sum_cons] at hz
    exact no_small_sum hb hb' v (fun x hx => hu x (Multiset.mem_cons_of_mem hx)) (by linarith)
  have bounds (x : ℝ) (hx : x ∈ u) : -70/100 ≤ x ∧ x ≤ -41/100 :=
    (hu x hx).resolve_left (by rintro rfl; contradiction)
  have card : u.card = 3 := by
    have sb := sum_bounds u _ _ bounds
    have lo : (2 : ℝ) < u.card := by linarith [sb.1]
    have sub := (Multiset.le_cons_self u 1).trans hsub
    have total : u.sum ≤ u.card * (-1/2 : ℝ) + 1/10 := by
      have small (v : Multiset ℝ) (hv : v ≤ T) (subv : v ≤ u) : v.sum ≤ v.card * (-1/2 : ℝ) := by
        refine (sum_bounds v (-70/100) (-1/2) ?_).2
        intro x hx
        have bx := bounds x (Multiset.mem_of_le subv hx)
        rcases hT x (Multiset.mem_of_le hv hx) with h|h|h
        · exfalso; linarith
        · exfalso; linarith
        · exact h
      by_cases h : c ∈ u
      · obtain ⟨v, he⟩ := Multiset.exists_cons_of_mem h
        rw [he, Multiset.cons_le_cons_iff] at sub
        have hh := small v sub (by rw [he]; exact Multiset.le_cons_self _ _)
        rw [he, Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
        linarith
      · have hh := small u ((Multiset.le_cons_of_notMem h).mp sub) le_rfl
        linarith
    have hi : (u.card : ℝ) < 4 := by linarith
    have lo' : 2 < u.card := by exact_mod_cast lo
    have hi' : u.card < 4 := by exact_mod_cast hi
    omega
  obtain ⟨x,y,z,hord⟩ := List.length_eq_three.mp (show (u.sort (· ≥ ·)).length = 3 by simpa using card)
  have hsort := u.pairwise_sort (· ≥ ·)
  rw [hord] at hsort
  simp at hsort
  have heq : u = x ::ₘ y ::ₘ z ::ₘ 0 := by
    rw [← u.sort_eq (· ≥ ·), hord]; rfl
  have bx := bounds x (by rw [heq]; simp)
  have bz := bounds z (by rw [heq]; simp)
  refine ⟨x,y,z, by rw [heq, Multiset.cons_swap b 1], by linarith, ?_, ?_, bz.1⟩ <;> tauto

private lemma impossible (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : Fintype.card ι = n) (M : Matrix ι ι ℝ) (hp : ∀ i j, 0 ≤ M i j) (hs : M.IsSymm)
    {b c : ℝ} {T : Multiset ℝ} (hb : 70/100 < b) (hb' : b < 71/100)
    (hc : -42/100 < c) (hc' : c < -41/100) (hT : ∀ x ∈ T, tailValue x)
    (hin : b ∈ M.charpoly.roots) (hsub : M.charpoly.roots ≤ b ::ₘ c ::ₘ T)
    (hz : M.charpoly.roots.sum = 0) : False := by
  classical
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    by_cases hrep : (1 : ℝ) ::ₘ 1 ::ₘ 0 ≤ M.charpoly.roots
    · obtain ⟨v, he, ⟨i, hi⟩, ⟨j, hj⟩⟩ := fixed_zero hs hrep
      have top : ∀ x ∈ M.charpoly.roots, x ≤ 1 := by
        intro x hx
        rcases Multiset.mem_cons.mp (Multiset.mem_of_le hsub hx) with rfl | h
        · linarith
        rcases Multiset.mem_cons.mp h with rfl | h
        · linarith
        rcases hT x h with h|h|⟨_,h⟩ <;> linarith
      have ev := positive_fixed hs hp top v he
      let p (a : ι) := v a = 0
      let A : Matrix (Subtype p) (Subtype p) ℝ := M.submatrix Subtype.val Subtype.val
      let B : Matrix {a // ¬p a} {a // ¬p a} ℝ := M.submatrix Subtype.val Subtype.val
      have zero (a : Subtype p) (d : {a // ¬ p a}) : M a d = 0 := by
        have eq : ∑ k, M a k * |v k| = 0 := (congrFun ev a).trans (abs_eq_zero.mpr a.property)
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hp a k) (abs_nonneg (v k)))).mp
          eq d (mem_univ _)
        exact (mul_eq_zero.mp h).resolve_right (abs_ne_zero.mpr d.property)
      have decomp : M.charpoly.roots = A.charpoly.roots + B.charpoly.roots := by
        have eq : reindex (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm M = fromBlocks A 0 0 B := by
          ext a d
          rcases a with a|a <;> rcases d with d|d
          · rfl
          · exact zero a d
          · exact (hs.apply d a).trans (zero d a)
          · rfl
        rw [← charpoly_reindex (Equiv.sumCompl p).symm M, eq, charpoly_fromBlocks_zero₁₂,
          roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero)]
      have sa : A.IsSymm := hs.submatrix _
      have sb : B.IsSymm := hs.submatrix _
      have za : 0 ≤ A.charpoly.roots.sum := by
        rw [← trace_eq_sum_roots_charpoly_of_splits (isHermitian_iff_isSymm.mpr sa).splits_charpoly]
        exact Finset.sum_nonneg (fun _ _ => hp _ _)
      have zb : 0 ≤ B.charpoly.roots.sum := by
        rw [← trace_eq_sum_roots_charpoly_of_splits (isHermitian_iff_isSymm.mpr sb).splits_charpoly]
        exact Finset.sum_nonneg (fun _ _ => hp _ _)
      rw [decomp] at hin hsub hz
      rw [Multiset.sum_add] at hz
      rcases Multiset.mem_add.mp hin with ha|hd
      · exact ih _ ((Fintype.card_subtype_lt (p := p) (x := j) hj).trans_eq hn) rfl A
          (fun _ _ => hp _ _) sa ha ((Multiset.le_add_right _ _).trans hsub) (by linarith)
      · exact ih _ ((Fintype.card_subtype_lt (p := fun a => ¬p a) (x := i) (not_not.mpr hi)).trans_eq hn) rfl B
          (fun _ _ => hp _ _) sb hd ((Multiset.le_add_left _ _).trans hsub) (by linarith)
    · obtain ⟨x,y,z,hr,hx,hy,hz',bz⟩ := classify hb hb' hc hc' hT hin hsub hz hrep
      have sp := (isHermitian_iff_isSymm.mpr hs).splits_charpoly
      have card := sp.natDegree_eq_card_roots
      simp [hr] at card
      let e : ι ≃ Fin 5 := Fintype.equivFinOfCardEq card
      let L : Fin 5 → ℝ := ![1,b,x,y,z]
      have order : Antitone L := by
        rw [Fin.antitone_iff_succ_le]
        intro i
        fin_cases i
        · change b ≤ 1; linarith
        · exact hx
        · exact hy
        · exact hz'
      have poly : (reindex e e M).charpoly = ∏ i, (X - C (L i)) := by
        rw [charpoly_reindex, sp.eq_prod_roots_of_monic M.charpoly_monic, hr]
        simp [Fin.prod_univ_succ, L]
      have lb : 0 ≤ 1 + x + y := thm31 (reindex e e M) L (fun _ _ => hp _ _)
        (hs.submatrix e.symm) poly order
      rw [hr] at hz
      simp only [Multiset.sum_cons, Multiset.sum_zero] at hz
      linarith

theorem solution (n : ℕ) (hn : n = 5 ∨ 7 ≤ n) : ∃ Λ : Fin n → ℝ, Λ ∈ RDIEP n ∧ Λ ∉ SNIEP n := by
  obtain ⟨L, hL, hz, b, c, T, he, hb, hb', hc, hc', ht⟩ := construction n hn
  refine ⟨L, hL, ?_⟩
  rintro ⟨M, hp, hs, hM⟩
  have hr : M.charpoly.roots = univ.val.map L := by
    rw [hM, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  exact impossible n (Fintype.card_fin _) M hp hs hb hb' hc hc' ht
    (by rw [hr, he]; simp) (hr.trans he).le (by rw [hr]; exact hz)
