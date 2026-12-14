-- Prove2me | solution 1 for SivanLPTensor.Recovery.rank_one_blocks
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:02:30.174219+00:00
-- url     : https://prove2.me/submissions/bb905928-e190-4def-917a-fa297c850b47

import Definitions.hex_4b.hex_92.Def_SivanLPTensor_Recovery_geometryModel

namespace SivanLPTensor.Recovery
open scoped BigOperators
end SivanLPTensor.Recovery

open SivanLPTensor.Recovery
open scoped BigOperators

namespace P2M_77406065

/-- The alternation of a frame is a determinant (rows indexed by the tensor positions). -/
lemma alt_eq_det {I : Type} [Fintype I] {k : ℕ} (E : Matrix I (Fin k) ℝ) (γ : Fin k → I) :
    alt E γ = Matrix.det (Matrix.of fun i l => E (γ i) l) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp [alt, Matrix.transpose_apply, Matrix.of_apply]

lemma alt_eq_det' {I : Type} [Fintype I] {k : ℕ} (E : Matrix I (Fin k) ℝ) (γ : Fin k → I) :
    alt E γ = Matrix.det (Matrix.of fun l i => E (γ i) l) := by
  rw [Matrix.det_apply']
  simp [alt, Matrix.of_apply]

lemma append_eq_snoc {I : Type} {d : ℕ} (β : Fin d → I) (x y : I) :
    Fin.append β (fun j : Fin 2 => if j = 0 then x else y) =
      Fin.snoc (α := fun _ => I) (Fin.snoc (α := fun _ => I) β x) y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    have : (Fin.castAdd 2 i : Fin (d + 2)) = Fin.castSucc (Fin.castSucc i) := Fin.ext rfl
    rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.append_right]
    fin_cases i
    · have : (Fin.natAdd d (0 : Fin 2) : Fin (d + 2)) = Fin.castSucc (Fin.last d) := Fin.ext rfl
      simp [this]
    · have : (Fin.natAdd d (1 : Fin 2) : Fin (d + 2)) = Fin.last (d + 1) := Fin.ext rfl
      simp [this]

lemma rows_snoc {I : Type} {d : ℕ} (E : I → Fin (d + 2) → ℝ) (β : Fin d → I) (x y : I) :
    (fun i => E (Fin.snoc (α := fun _ => I) (Fin.snoc (α := fun _ => I) β x) y i)) =
      Fin.snoc (α := fun _ => Fin (d + 2) → ℝ)
        (Fin.snoc (α := fun _ => Fin (d + 2) → ℝ) (fun t => E (β t)) (E x)) (E y) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i =>
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp

/-- The bilinear form `(u, w) ↦ det [R; u; w]`. -/
noncomputable def G {d : ℕ} (R : Fin d → Fin (d + 2) → ℝ) :
    (Fin (d + 2) → ℝ) →ₗ[ℝ] (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating : (Fin (d + 2) → ℝ) [⋀^Fin (d + 2)]→ₗ[ℝ] ℝ).toMultilinearMap.curryRight.curryRight R

lemma G_apply {d : ℕ} (R : Fin d → Fin (d + 2) → ℝ) (u w : Fin (d + 2) → ℝ) :
    G R u w = Matrix.det (Matrix.of (Fin.snoc (Fin.snoc R u) w : Fin (d + 2) → Fin (d + 2) → ℝ)) :=
  rfl

lemma G_self {d : ℕ} (R : Fin d → Fin (d + 2) → ℝ) (u : Fin (d + 2) → ℝ) : G R u u = 0 := by
  rw [G_apply]
  apply Matrix.det_zero_of_row_eq (i := Fin.castSucc (Fin.last d)) (j := Fin.last (d + 1))
  · exact (Fin.castSucc_lt_last _).ne
  · funext l
    simp [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]

lemma G_antisymm {d : ℕ} (R : Fin d → Fin (d + 2) → ℝ) (u w : Fin (d + 2) → ℝ) :
    G R w u = - G R u w := by
  have h := G_self R (u + w)
  simp only [map_add, LinearMap.add_apply, G_self, zero_add, add_zero] at h
  linarith

variable {d : ℕ} {n : Fin (d + 2) → ℕ}

/-- The embedded factor matrix. -/
noncomputable def Emat (a : (j : Fin (d + 2)) → Fin (n j) → ℝ) :
    Matrix (BlockIndex n) (Fin (d + 2)) ℝ :=
  fun x j => embed j (a j) x

lemma Emat_eq_sum (a : (j : Fin (d + 2)) → Fin (n j) → ℝ) (z : BlockIndex n) (l : Fin (d + 2)) :
    Emat a z l = ∑ c : Fin (n l), a l c * (if z.1 = l ∧ z.2.val = c.val then 1 else 0) := by
  obtain ⟨j, x⟩ := z
  by_cases h : j = l
  · subst h
    simp [Emat, embed, Fin.val_inj]
  · simp [Emat, embed, h]

lemma altInput_pure (a : (j : Fin (d + 2)) → Fin (n j) → ℝ) :
    altInput (pureTensor a) = alt (Emat a) := by
  funext γ
  let u : (l : Fin (d + 2)) → Fin (n l) → Fin (d + 2) → ℝ :=
    fun l c i => if (γ i).1 = l ∧ (γ i).2.val = c.val then 1 else 0
  have hrow : (Matrix.of fun l i => Emat a (γ i) l) = fun l => ∑ c, a l c • u l c := by
    funext l i
    simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u]
    exact Emat_eq_sum a (γ i) l
  rw [alt_eq_det', hrow]
  have hsum := (Matrix.detRowAlternating :
    (Fin (d + 2) → ℝ) [⋀^Fin (d + 2)]→ₗ[ℝ] ℝ).toMultilinearMap.map_sum (fun l c => a l c • u l c)
  simp only [AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ] at hsum
  rw [show Matrix.det (fun l => ∑ c, a l c • u l c) =
    Matrix.detRowAlternating (fun l => ∑ c, a l c • u l c) from rfl, hsum]
  simp only [altInput, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [alt_eq_det']
  rfl

lemma contract_alt (P : Matrix (Fin d) (BlockIndex n) ℝ)
    (E : Matrix (BlockIndex n) (Fin (d + 2)) ℝ) (x y : BlockIndex n) :
    contract P (alt E) x y = G (fun t => ∑ i, P t i • E i) (E x) (E y) := by
  have h1 : ∀ β : Fin d → BlockIndex n,
      alt E (Fin.append β (fun j : Fin 2 => if j = 0 then x else y)) =
        G (fun t => E (β t)) (E x) (E y) := by
    intro β
    rw [alt_eq_det, append_eq_snoc, G_apply]
    congr 1
    ext i l
    simp only [Matrix.of_apply]
    exact congrFun (congrFun (rows_snoc (fun z => E z) β x y) i) l
  simp only [contract, h1]
  simp only [G]
  rw [MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]

lemma Emat_row (a : (j : Fin (d + 2)) → Fin (n j) → ℝ) (j : Fin (d + 2)) (x : Fin (n j)) :
    Emat a ⟨j, x⟩ = a j x • Pi.single j 1 := by
  funext l
  by_cases h : j = l
  · subst h
    simp [Emat, embed]
  · simp [Emat, embed, h, Pi.single_apply, Ne.symm h]

lemma remaining_eq (j k : Fin (d + 2)) (hjk : j < k) :
    remaining (d + 2) j k =
      List.ofFn (fun s : Fin d => k.succAbove ((⟨j.val, by omega⟩ : Fin (d + 1)).succAbove s)) := by
  set j' : Fin (d + 1) := ⟨j.val, by omega⟩ with hj'
  have hkj : k.succAbove j' = j := by
    rw [Fin.succAbove_of_castSucc_lt]
    · exact Fin.ext rfl
    · rw [Fin.lt_def]
      exact hjk
  apply List.SortedLT.eq_of_mem_iff
  · unfold remaining
    exact ((List.sortedLT_finRange _).pairwise.filter _).sortedLT
  · rw [List.sortedLT_ofFn_iff]
    exact (Fin.strictMono_succAbove k).comp (Fin.strictMono_succAbove j')
  · intro t
    simp only [remaining, List.mem_filter, List.mem_finRange, true_and, List.mem_ofFn,
      decide_eq_true_eq]
    constructor
    · rintro ⟨htj, htk⟩
      obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq htk
      have hu' : u ≠ j' := by
        rintro rfl
        exact htj (hu.symm.trans hkj)
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hu'
      exact ⟨s, by rw [hs, hu]⟩
    · rintro ⟨s, rfl⟩
      constructor
      · intro h
        rw [← hkj] at h
        exact Fin.succAbove_ne j' s (Fin.succAbove_right_injective h)
      · exact Fin.succAbove_ne k _

lemma det_two_singles (R : Fin d → Fin (d + 2) → ℝ) (j k : Fin (d + 2)) (hjk : j < k) :
    G R (Pi.single j 1) (Pi.single k 1) =
      (-1) ^ (j.val + k.val + 1) *
        Matrix.det (Matrix.of fun t s => R t ((remaining (d + 2) j k)[s.val]?.getD 0)) := by
  set j' : Fin (d + 1) := ⟨j.val, by omega⟩ with hj'
  have hkj : k.succAbove j' = j := by
    rw [Fin.succAbove_of_castSucc_lt]
    · exact Fin.ext rfl
    · rw [Fin.lt_def]
      exact hjk
  have hminor : (Matrix.of fun t s => R t ((remaining (d + 2) j k)[s.val]?.getD 0)) =
      Matrix.of fun t s => R t (k.succAbove (j'.succAbove s)) := by
    ext t s
    simp [remaining_eq j k hjk, j']
  rw [hminor, G_apply, Matrix.det_succ_row _ (Fin.last (d + 1))]
  rw [Finset.sum_eq_single k]
  · rw [Matrix.det_succ_row _ (Fin.last d)]
    rw [Finset.sum_eq_single j']
    · simp [Matrix.submatrix_apply, Matrix.of_apply, hkj]
      have hsub : (Matrix.of (Fin.snoc (Fin.snoc R (Pi.single j 1)) (Pi.single k 1) :
          Fin (d + 2) → Fin (d + 2) → ℝ)).submatrix (Fin.castSucc ∘ Fin.castSucc)
            (k.succAbove ∘ j'.succAbove) = Matrix.of fun t s => R t (k.succAbove (j'.succAbove s)) := by
        ext t s
        simp [Matrix.submatrix_apply, Matrix.of_apply]
      rw [hsub]
      have hj'v : (j' : ℕ) = j := rfl
      rw [hj'v, ← mul_assoc, ← pow_add]
      have h2 : d + 1 + (k : ℕ) + (d + (j : ℕ)) = ((j : ℕ) + k + 1) + 2 * d := by ring
      rw [h2, pow_add, pow_mul]
      simp
    · intro l' _ hl'
      simp [Matrix.submatrix_apply, Matrix.of_apply]
      left
      rw [Pi.single_apply, if_neg]
      intro h
      rw [← hkj] at h
      exact hl' (Fin.succAbove_right_injective h)
    · simp
  · intro l _ hl
    simp [Matrix.of_apply, Pi.single_apply, hl]
  · simp

lemma omega_pure (a : (j : Fin (d + 2)) → Fin (n j) → ℝ) (P : Matrix (Fin d) (BlockIndex n) ℝ)
    (j k : Fin (d + 2)) (x : Fin (n j)) (y : Fin (n k)) :
    omega (pureTensor a) P ⟨j, x⟩ ⟨k, y⟩ =
      a j x * a k y * G (fun t => ∑ i, P t i • Emat a i) (Pi.single j 1) (Pi.single k 1) := by
  rw [omega, altInput_pure, contract_alt, Emat_row, Emat_row]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end P2M_77406065

open P2M_77406065

theorem solution {d : ℕ} {n : Fin (d + 2) → ℕ}
    (hd : 1 ≤ d) (hn : ∀ j, 0 < n j)
    (a : (j : Fin (d + 2)) → Fin (n j) → ℝ) (ha : ∀ j, a j ≠ 0)
    (P : Matrix (Fin d) (BlockIndex n) ℝ) :
    (omega (pureTensor a) P).transpose = -omega (pureTensor a) P ∧
    (∀ j x y, omega (pureTensor a) P ⟨j,x⟩ ⟨j,y⟩ = 0) ∧
    ∀ j k : Fin (d + 2), j < k →
      let E : Matrix (BlockIndex n) (Fin (d + 2)) ℝ := fun x j => embed j (a j) x
      let c := (-1 : ℝ) ^ (j.val + k.val + 1) * Matrix.det (deletedMinor P E j k)
      (∀ x y, omega (pureTensor a) P ⟨j,x⟩ ⟨k,y⟩ = c * a j x * a k y) ∧
      (Matrix.det (deletedMinor P E j k) ≠ 0 →
        (Submodule.span ℝ (Set.range (fun y => fun x => omega (pureTensor a) P ⟨j,x⟩ ⟨k,y⟩)) =
          Submodule.span ℝ {a j}) ∧
        (Submodule.span ℝ (Set.range (fun x => fun y => omega (pureTensor a) P ⟨j,x⟩ ⟨k,y⟩)) =
          Submodule.span ℝ {a k})) := by
  set R : Fin d → Fin (d + 2) → ℝ := fun t => ∑ i, P t i • Emat a i with hR
  have hom : ∀ (j k : Fin (d + 2)) (x : Fin (n j)) (y : Fin (n k)),
      omega (pureTensor a) P ⟨j, x⟩ ⟨k, y⟩ =
        a j x * a k y * G R (Pi.single j 1) (Pi.single k 1) :=
    fun j k x y => omega_pure a P j k x y
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨j, x⟩ ⟨k, y⟩
    rw [Matrix.transpose_apply, Matrix.neg_apply, hom, hom, G_antisymm]
    ring
  · intro j x y
    rw [hom, G_self, mul_zero]
  · intro j k hjk E c
    have hdm : deletedMinor P E j k =
        Matrix.of fun t s => R t ((remaining (d + 2) j k)[s.val]?.getD 0) := by
      ext t s
      simp [deletedMinor, R, Finset.sum_apply, Emat, E]
    have hc : c = G R (Pi.single j 1) (Pi.single k 1) := by
      show (-1 : ℝ) ^ (j.val + k.val + 1) * Matrix.det (deletedMinor P E j k) = _
      rw [hdm, det_two_singles R j k hjk]
    have hfirst : ∀ x y, omega (pureTensor a) P ⟨j,x⟩ ⟨k,y⟩ = c * a j x * a k y := by
      intro x y
      rw [hom, hc]
      ring
    refine ⟨hfirst, fun hdet => ?_⟩
    have hc0 : c ≠ 0 := by
      show (-1 : ℝ) ^ (j.val + k.val + 1) * Matrix.det (deletedMinor P E j k) ≠ 0
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet
    obtain ⟨y0, hy0⟩ : ∃ y, a k y ≠ 0 := by
      by_contra h
      push Not at h
      exact ha k (funext h)
    obtain ⟨x0, hx0⟩ : ∃ x, a j x ≠ 0 := by
      by_contra h
      push Not at h
      exact ha j (funext h)
    constructor
    · have hf : (fun y => fun x => omega (pureTensor a) P ⟨j,x⟩ ⟨k,y⟩) =
          fun y => (c * a k y) • a j := by
        funext y x
        rw [hfirst, Pi.smul_apply, smul_eq_mul]
        try ring
      rw [hf]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have hmem := Submodule.smul_mem (Submodule.span ℝ (Set.range fun y => (c * a k y) • a j))
          (c * a k y0)⁻¹ (Submodule.subset_span ⟨y0, rfl⟩)
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc0 hy0), one_smul] at hmem
    · have hf : (fun x => fun y => omega (pureTensor a) P ⟨j,x⟩ ⟨k,y⟩) =
          fun x => (c * a j x) • a k := by
        funext x y
        rw [hfirst, Pi.smul_apply, smul_eq_mul]
        try ring
      rw [hf]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have hmem := Submodule.smul_mem (Submodule.span ℝ (Set.range fun x => (c * a j x) • a k))
          (c * a j x0)⁻¹ (Submodule.subset_span ⟨x0, rfl⟩)
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc0 hx0), one_smul] at hmem
