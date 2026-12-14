-- Prove2me | solution 1 for ChainMapGadgets.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:08:35.149348+00:00
-- url     : https://prove2.me/submissions/e146e4ab-bcfb-4160-9bee-fc00a6363a2d

import Mathlib
import Definitions.hex_ee.hex_80.Def_ChainMapGadgets_Vectorisation

set_option autoImplicit false

open Matrix

open ChainMapGadgets

namespace P2M_87953bdb

open scoped Kronecker

/-- Over `ZMod 2`, a sum of two matrices vanishes iff they are equal. -/
lemma add_eq_zero_iff_eq_mod_two {m n : Type*} (X Y : Matrix m n (ZMod 2)) :
    X + Y = 0 ↔ X = Y := by
  constructor
  · intro h
    have hX : X = -Y := eq_neg_of_add_eq_zero_left h
    rw [hX]
    ext i j
    simp [ZMod.neg_eq_self_mod_two]
  · rintro rfl
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply]
    generalize X i j = a
    revert a
    decide

/-- The key computation: `M 𝒱(γ) = (vec(H_Zᴬᵀ γ₂ + γ₁ H_Zᴮᵀ), vec(H_Xᴬ γ₁ + γ₀ H_Xᴮ))`. -/
lemma matM_mulVec_vecV (B A : CSSCode)
    (γ : Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2) × Matrix (Fin A.n) (Fin B.n) (ZMod 2) ×
      Matrix (Fin A.rX) (Fin B.rX) (ZMod 2)) :
    matM B A *ᵥ vecV B A γ =
      Sum.elim (vec (A.HZᵀ * γ.1 + γ.2.1 * B.HZᵀ)) (vec (A.HX * γ.2.1 + γ.2.2 * B.HX)) := by
  unfold matM vecV
  rw [fromRows_mulVec, fromCols_mulVec, fromCols_mulVec, fromCols_mulVec, fromCols_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, kronecker_mulVec_vec, zero_mulVec,
    transpose_one, transpose_transpose, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
    vec_add]

end P2M_87953bdb

open P2M_87953bdb in
theorem solution (A B : CSSCode) :
    ∃ e : HomCh B A ≃ₗ[ZMod 2] LinearMap.ker (mulVecLin (matM B A)),
      ∀ γ : HomCh B A, (e γ : ((Fin B.rZ × Fin A.rZ) ⊕ (Fin B.n × Fin A.n)) ⊕
        (Fin B.rX × Fin A.rX) → ZMod 2) = vecV B A γ := by
  -- `𝒱` as a linear map on the ambient space
  let L : (Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2) × Matrix (Fin A.n) (Fin B.n) (ZMod 2) ×
      Matrix (Fin A.rX) (Fin B.rX) (ZMod 2)) →ₗ[ZMod 2]
      (((Fin B.rZ × Fin A.rZ) ⊕ (Fin B.n × Fin A.n)) ⊕ (Fin B.rX × Fin A.rX) → ZMod 2) :=
    { toFun := vecV B A
      map_add' := by
        intro x y
        ext ((i | i) | i) <;> rfl
      map_smul' := by
        intro c x
        ext ((i | i) | i) <;> rfl }
  have hmem : ∀ γ : HomCh B A, L γ ∈ LinearMap.ker (mulVecLin (matM B A)) := by
    rintro ⟨γ, h1, h2⟩
    rw [LinearMap.mem_ker, mulVecLin_apply]
    change matM B A *ᵥ vecV B A γ = 0
    rw [matM_mulVec_vecV, (add_eq_zero_iff_eq_mod_two _ _).2 h1,
      (add_eq_zero_iff_eq_mod_two _ _).2 h2]
    ext (i | i) <;> rfl
  let f : HomCh B A →ₗ[ZMod 2] LinearMap.ker (mulVecLin (matM B A)) :=
    (L.comp (HomCh B A).subtype).codRestrict _ hmem
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x2, x1, x0⟩, hx⟩ ⟨⟨y2, y1, y0⟩, hy⟩ hxy
      have h : vecV B A (x2, x1, x0) = vecV B A (y2, y1, y0) := congrArg Subtype.val hxy
      have e2 : x2 = y2 := by
        ext i j
        exact congrFun h (Sum.inl (Sum.inl (j, i)))
      have e1 : x1 = y1 := by
        ext i j
        exact congrFun h (Sum.inl (Sum.inr (j, i)))
      have e0 : x0 = y0 := by
        ext i j
        exact congrFun h (Sum.inr (j, i))
      subst e2 e1 e0
      rfl
    · rintro ⟨v, hv⟩
      let γ : Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2) × Matrix (Fin A.n) (Fin B.n) (ZMod 2) ×
          Matrix (Fin A.rX) (Fin B.rX) (ZMod 2) :=
        (Matrix.of fun i j => v (Sum.inl (Sum.inl (j, i))),
          Matrix.of fun i j => v (Sum.inl (Sum.inr (j, i))),
          Matrix.of fun i j => v (Sum.inr (j, i)))
      have hγv : vecV B A γ = v := by
        ext ((⟨j, i⟩ | ⟨j, i⟩) | ⟨j, i⟩) <;> rfl
      have hker : matM B A *ᵥ vecV B A γ = 0 := by
        rw [hγv]
        rw [LinearMap.mem_ker, mulVecLin_apply] at hv
        exact hv
      rw [matM_mulVec_vecV] at hker
      have k1 : vec (A.HZᵀ * γ.1 + γ.2.1 * B.HZᵀ) = 0 := by
        ext x
        exact congrFun hker (Sum.inl x)
      have k2 : vec (A.HX * γ.2.1 + γ.2.2 * B.HX) = 0 := by
        ext x
        exact congrFun hker (Sum.inr x)
      rw [vec_eq_zero_iff, add_eq_zero_iff_eq_mod_two] at k1 k2
      refine ⟨⟨γ, k1, k2⟩, ?_⟩
      apply Subtype.ext
      exact hγv
  exact ⟨LinearEquiv.ofBijective f hbij, fun γ => rfl⟩
