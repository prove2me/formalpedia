-- Prove2me | solution 1 for ChainMapGadgets.proposition_B_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:19:00.323682+00:00
-- url     : https://prove2.me/submissions/2c7eba76-754a-455e-90eb-b1597948332d

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix

open ChainMapGadgets

namespace P2M_65e59fdf

/-- Column-wise lifting: if every column of `Q` lies in the column space of `P`,
then `Q = P * X` for some matrix `X`. -/
theorem lift_aux {K : Type*} [CommRing K] {m k l : Type*} [Fintype k]
    (P : Matrix m k K) (Q : Matrix m l K)
    (h : ∀ j, ∃ w, P *ᵥ w = fun i => Q i j) : ∃ X : Matrix k l K, P * X = Q := by
  choose w hw using h
  refine ⟨Matrix.of fun i j => w j i, ?_⟩
  ext i j
  have := congrFun (hw j) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

/-- Factorization: over a field, if `ker R ≤ ker S` then `S = Y * R` for some matrix `Y`. -/
theorem factor_aux {K : Type*} [Field K] {n p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    (R : Matrix p n K) (S : Matrix q n K)
    (h : LinearMap.ker (mulVecLin R) ≤ LinearMap.ker (mulVecLin S)) :
    ∃ Y : Matrix q p K, S = Y * R := by
  let f := mulVecLin R
  let φ : LinearMap.range f →ₗ[K] (q → K) :=
    ((LinearMap.ker f).liftQ (mulVecLin S) h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend φ
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  have key := congrArg (fun F => F ⟨f v, LinearMap.mem_range_self f v⟩) hg
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at key
  rw [LinearMap.comp_apply, show (toLin' R) v = f v from rfl, key]
  simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  rfl

/-- Proposition 2.2: characterisation of `Hom₁(B, A)` (same proof as the accepted one). -/
theorem prop22 (A B : CSSCode) (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :
    γ1 ∈ Hom1 B A ↔
      (B.boundaries.map (mulVecLin γ1) ≤ A.boundaries ∧
        B.cycles.map (mulVecLin γ1) ≤ A.cycles) := by
  constructor
  · rw [Hom1, Submodule.mem_map]
    rintro ⟨⟨γ2, γ1', γ0⟩, ⟨h1, h2⟩, hγ⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
      LinearMap.fst_apply] at hγ h1 h2
    subst hγ
    constructor
    · rintro _ ⟨v, ⟨w, rfl⟩, rfl⟩
      refine ⟨γ2 *ᵥ w, ?_⟩
      simp only [mulVecLin_apply, mulVec_mulVec, h1]
    · rintro _ ⟨v, hv, rfl⟩
      simp only [CSSCode.cycles, SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
      rw [mulVec_mulVec, h2, ← mulVec_mulVec, hv, mulVec_zero]
  · rintro ⟨h9, h10⟩
    obtain ⟨γ2, hγ2⟩ : ∃ X, A.HZᵀ * X = γ1 * B.HZᵀ := by
      apply lift_aux
      intro j
      have hmem : γ1 *ᵥ (B.HZᵀ *ᵥ Pi.single j 1) ∈ A.boundaries :=
        h9 (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _))
      obtain ⟨w, hw⟩ := hmem
      refine ⟨w, ?_⟩
      rw [mulVecLin_apply] at hw
      rw [hw, mulVec_mulVec, mulVec_single_one]
      rfl
    obtain ⟨γ0, hγ0⟩ : ∃ Y, A.HX * γ1 = Y * B.HX := by
      apply factor_aux
      intro v hv
      have hmem : γ1 *ᵥ v ∈ A.cycles := h10 (Submodule.mem_map_of_mem hv)
      simp only [CSSCode.cycles, LinearMap.mem_ker, mulVecLin_apply] at hmem ⊢
      rw [← mulVec_mulVec, hmem]
    rw [Hom1, Submodule.mem_map]
    exact ⟨⟨γ2, γ1, γ0⟩, ⟨hγ2, hγ0⟩, rfl⟩

end P2M_65e59fdf

theorem solution (A B : CSSCode) (ζ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :
    ζ1 ∈ Diag1 B A ↔
      ((LinearMap.range (mulVecLin B.HXᵀ)).map (mulVecLin ζ1) ≤ A.boundaries ∧
        (LinearMap.ker (mulVecLin (B.HZᵀ)ᵀ)).map (mulVecLin ζ1) ≤ A.cycles) := by
  rw [Diag1, transpose_transpose]
  exact P2M_65e59fdf.prop22 A B.dual ζ1

