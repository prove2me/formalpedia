-- Prove2me | solution 1 for IntegerMatrixMortality.FixedImage.rank_one_conversion
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:15:14.042393+00:00
-- url     : https://prove2.me/submissions/a233bb3e-b5a7-41a3-9146-19535ee781f8

import Definitions.hex_fb.hex_9e.Def_IntegerMatrixMortality_FixedImage_ScanInterfaces

set_option autoImplicit false

open IntegerMatrixMortality.FixedImage

namespace P2M_77655650

open Matrix

lemma rat_outer (u lam : Fin 2 → ℤ) :
    rationalMatrix (OuterProduct u lam) =
      Matrix.vecMulVec (integerColumn u) (integerColumn lam) := by
  ext i j
  simp [rationalMatrix, OuterProduct, integerColumn, Matrix.vecMulVec]

lemma intCol_ne_zero (u : Fin 2 → ℤ) (hu : u ≠ 0) : integerColumn u ≠ 0 := by
  intro h
  apply hu
  funext i
  have := congrFun h i
  simpa [integerColumn] using this

lemma mem_rowKernel (lam : Fin 2 → ℤ) (x : QVec) :
    x ∈ rowKernel lam ↔ integerColumn lam ⬝ᵥ x = 0 := by
  rw [rowKernel, LinearMap.mem_ker]
  change (Matrix.toLin' (Matrix.of fun (_ : Fin 1) (j : Fin 2) => (lam j : ℚ))) x = 0 ↔ _
  rw [Matrix.toLin'_apply]
  constructor
  · intro h
    have := congrFun h 0
    simpa [Matrix.mulVec, integerColumn, dotProduct] using this
  · intro h
    funext i
    fin_cases i
    simpa [Matrix.mulVec, integerColumn, dotProduct] using h

lemma det_prod_ne_zero (G : Finset QMat) (hG : ∀ A ∈ G, A.det ≠ 0) :
    ∀ L : List QMat, (∀ A ∈ L, A ∈ G) → L.prod.det ≠ 0 := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons A L ih =>
    intro h
    rw [List.prod_cons, Matrix.det_mul]
    exact mul_ne_zero (hG A (h A (by simp))) (ih (fun B hB => h B (by simp [hB])))

lemma vmv_mulVec (a b x : QVec) : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

end P2M_77655650

open P2M_77655650

open scoped Matrix

theorem solution
    (G : Finset QMat) (hG : ∀ A ∈ G, A.det ≠ 0)
    (s t : Submodule ℚ QVec) (hs : IsRationalLine s) (ht : IsRationalLine t)
    (u lam : Fin 2 → ℤ) (hu : u ≠ 0) (hlam : lam ≠ 0)
    (hus : Submodule.span ℚ {integerColumn u} = s) (hlamt : rowKernel lam = t) :
      let R := OuterProduct u lam
      R ≠ 0 ∧ Module.finrank ℚ (LinearMap.range (matrixLinear (rationalMatrix R))) = 1 ∧
      LinearMap.range (matrixLinear (rationalMatrix R)) = s ∧
      LinearMap.ker (matrixLinear (rationalMatrix R)) = t ∧
      (Mortal ((G : Set QMat) ∪ {rationalMatrix R}) ↔
        ∃ w : List QMat, (∀ A ∈ w, A ∈ G) ∧
          Submodule.map (matrixLinear (wordMatrix w)) s = t) := by
  intro R
  set u' : QVec := integerColumn u with hu'
  set l' : QVec := integerColumn lam with hl'
  have hRq : rationalMatrix R = Matrix.vecMulVec u' l' := rat_outer u lam
  have hu'0 : u' ≠ 0 := intCol_ne_zero u hu
  have hl'0 : l' ≠ 0 := intCol_ne_zero lam hlam
  have hR0 : R ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hlam
    intro h
    have := congrFun (congrFun h i) j
    simp [R, OuterProduct] at this
    tauto
  have hrange : LinearMap.range (matrixLinear (rationalMatrix R)) = s := by
    rw [← hus, hRq]
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [matrixLinear, Matrix.toLin'_apply, vmv_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hl'0
      refine ⟨Pi.single j (l' j)⁻¹, ?_⟩
      rw [matrixLinear, Matrix.toLin'_apply, vmv_mulVec, dotProduct_single,
        mul_inv_cancel₀ hj, one_smul]
  have hker : LinearMap.ker (matrixLinear (rationalMatrix R)) = t := by
    rw [← hlamt, hRq]
    ext x
    rw [mem_rowKernel, LinearMap.mem_ker, matrixLinear, Matrix.toLin'_apply, vmv_mulVec,
      smul_eq_zero]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h hu'0
    · intro h; exact Or.inl h
  refine ⟨hR0, by rw [hrange]; exact hs, hrange, hker, ?_⟩
  constructor
  · rintro ⟨w, -, hwG, hw0⟩
    by_contra hne
    have H : ∀ L : List QMat, (∀ A ∈ L, A ∈ G) → l' ⬝ᵥ (L.prod *ᵥ u') ≠ 0 := by
      intro L hL hzero
      apply hne
      refine ⟨L.reverse, fun A hA => hL A (List.mem_reverse.mp hA), ?_⟩
      have hW : wordMatrix L.reverse = L.prod := by simp [wordMatrix]
      rw [hW, ← hus, Submodule.map_span, Set.image_singleton]
      have hdet : L.prod.det ≠ 0 := det_prod_ne_zero G hG L hL
      have hv : L.prod *ᵥ u' ≠ 0 := by
        intro h0
        exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u', hu'0, h0⟩)
      have hv' : matrixLinear L.prod (integerColumn u) = L.prod *ᵥ u' := by
        rw [matrixLinear, Matrix.toLin'_apply]
      rw [hv']
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le, Set.singleton_subset_iff, ← hlamt]
        exact (mem_rowKernel lam _).mpr hzero
      · rw [finrank_span_singleton hv]; exact ht.symm
    have inv : ∀ L : List QMat, (∀ A ∈ L, A ∈ (G : Set QMat) ∪ {rationalMatrix R}) →
        L.prod.det ≠ 0 ∨ ∃ L' : List QMat, (∀ A ∈ L', A ∈ G) ∧ ∃ μ : QVec, μ ≠ 0 ∧
          L.prod = Matrix.vecMulVec (L'.prod *ᵥ u') μ := by
      intro L
      induction L with
      | nil => intro _; left; simp
      | cons A L ih =>
        intro hL
        have hA := hL A (by simp)
        have ihL := ih (fun B hB => hL B (by simp [hB]))
        rw [List.prod_cons]
        rcases hA with hA | hA
        · have hAG : A ∈ G := hA
          rcases ihL with h | ⟨L', hL', μ, hμ, hP⟩
          · left; rw [Matrix.det_mul]; exact mul_ne_zero (hG A hAG) h
          · right
            refine ⟨A :: L', ?_, μ, hμ, ?_⟩
            · intro B hB
              rcases List.mem_cons.mp hB with rfl | hB
              · exact hAG
              · exact hL' B hB
            · rw [hP, Matrix.mul_vecMulVec, List.prod_cons, ← Matrix.mulVec_mulVec]
        · have hAR : A = Matrix.vecMulVec u' l' := by
            rw [Set.mem_singleton_iff.mp hA]; exact hRq
          rcases ihL with h | ⟨L', hL', μ, hμ, hP⟩
          · right
            refine ⟨[], by simp, l' ᵥ* L.prod, ?_, ?_⟩
            · intro h0
              exact h (Matrix.exists_vecMul_eq_zero_iff.mp ⟨l', hl'0, h0⟩)
            · rw [hAR, Matrix.vecMulVec_mul]; simp
          · right
            refine ⟨[], by simp, (l' ⬝ᵥ (L'.prod *ᵥ u')) • μ, smul_ne_zero (H L' hL') hμ, ?_⟩
            rw [hAR, hP, Matrix.vecMulVec_mul_vecMulVec]; simp
    rcases inv w.reverse (fun A hA => hwG A (List.mem_reverse.mp hA)) with h | ⟨L', hL', μ, hμ, hP⟩
    · apply h; unfold wordMatrix at hw0; rw [hw0]; simp
    · unfold wordMatrix at hw0
      rw [hw0] at hP
      have ha : L'.prod *ᵥ u' ≠ 0 := by
        intro h0; apply H L' hL'; rw [h0]; simp
      exact Matrix.vecMulVec_ne_zero ha hμ hP.symm
  · rintro ⟨w, hwG, hmap⟩
    refine ⟨rationalMatrix R :: (w ++ [rationalMatrix R]), by simp, ?_, ?_⟩
    · intro A hA
      rcases List.mem_cons.mp hA with h | h
      · exact Or.inr h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl (hwG A h)
        · exact Or.inr (List.mem_singleton.mp h)
    · have hmem : wordMatrix w *ᵥ u' ∈ t := by
        rw [← hmap]
        refine ⟨u', ?_, ?_⟩
        · rw [← hus]; exact Submodule.subset_span rfl
        · rw [matrixLinear, Matrix.toLin'_apply]
      have hz : l' ⬝ᵥ (wordMatrix w *ᵥ u') = 0 := (mem_rowKernel lam _).mp (hlamt ▸ hmem)
      have hW : wordMatrix (rationalMatrix R :: (w ++ [rationalMatrix R])) =
          rationalMatrix R * (wordMatrix w * rationalMatrix R) := by
        simp [wordMatrix, List.prod_append]
      rw [hW, hRq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, hz]
      simp
