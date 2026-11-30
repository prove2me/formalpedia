-- Prove2me | solution 1 for PositivityTheory.KB.sMean_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:46:18.196141+00:00
-- url     : https://prove2.me/submissions/2a7a1151-9607-45f2-9975-e5facd8a0150

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_a6.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MeanLatticeCounts_CountableLatS
import Theorems.hex_48.hex_c5.Thm_PositivityTheory_KB_MeanLatticeAction_mean_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Pointwise
namespace PositivityTheory.KB.MeanLatticeAction
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
end PositivityTheory.KB.MeanLatticeAction
namespace PositivityTheory.KB
private theorem exists_actL_one_eq_of_mem_Pos {L : Type} [Field L] [NumberField L] {N : ℕ} (h : HS L N)
    (hh : h ∈ Pos L N) : ∃ x : Gp L N, actL x (one L N).1 = h := by
  have hone : ∀ w, mat ((one L N) : HS L N) w = 1 := by
    intro w; unfold one; simp [mat_mkHS]
  have hB : ∀ w, ∃ B : Matrix (Fin N) (Fin N) ℂ, mat h w = Bᴴ * B ∧ IsUnit B.det := by
    intro w
    open scoped ComplexOrder MatrixOrder in
    exact (by
      have hp : (mat h w).PosDef := by unfold Pos at hh; exact hh w
      obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
      refine ⟨B, hB, ?_⟩
      have h1 := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
      rw [hB, Matrix.det_mul] at h1
      exact isUnit_of_mul_isUnit_right h1)
  choose B hB hdet using hB
  refine ⟨fun w => (Matrix.nonsingInvUnit (B w) (hdet w))⁻¹, ?_⟩
  apply HS_ext
  intro w
  rw [mat_actL, hone, hB w, inv_inv, Matrix.mul_one]
  rfl
end PositivityTheory.KB
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Pointwise
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution : SMean := by
  intro L _ _ N q hN d ω _hc hγ hs hi
  have hmul : ∀ (a b : Gp L N) (t : HS L N), actL a (actL b t) = actL (a * b) t :=
    fun a b t => (actL_mul a b t).symm
  set I := ∫ y in d.D, fr ω (ofS L N y) ∂d.μ with hI
  set M : HS L N [⋀^Fin q]→L[ℝ] ℝ := (d.μ.real d.D)⁻¹ • I with hM0
  have hM : ∀ u : Gp L N, actL u (one L N).1 = (one L N).1 →
      M.compContinuousLinearMap (actL u) = M := by
    intro u hu
    have h1 := MeanLatticeAction.mean_inv hN d ω hγ hs hi hu
    ext v
    have h2 := congrArg (fun F : HS L N [⋀^Fin q]→L[ℝ] ℝ => F v) h1
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h2
    simp only [M, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply]
    rw [hI, h2]
  classical
  let ωb : Form (HS L N) q := fun h =>
    if hx : ∃ x : Gp L N, actL x (one L N).1 = h then M.compContinuousLinearMap (actL hx.choose⁻¹)
    else 0
  have hωb : ∀ z : Gp L N, ωb (actL z (one L N).1) = M.compContinuousLinearMap (actL z⁻¹) := by
    intro z
    have hx : ∃ x : Gp L N, actL x (one L N).1 = actL z (one L N).1 := ⟨z, rfl⟩
    simp only [ωb, dif_pos hx]
    have hy : actL hx.choose (one L N).1 = actL z (one L N).1 := hx.choose_spec
    generalize hx.choose = y at hy ⊢
    have hs1 : actL (y⁻¹ * z) (one L N).1 = (one L N).1 := by
      rw [← hmul, ← hy, hmul, inv_mul_cancel, actL_one]
    conv_rhs => rw [← hM _ hs1]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hmul]
    simp [mul_assoc]
  refine ⟨ωb, ?_, ?_⟩
  · intro g h hh
    obtain ⟨x, rfl⟩ := exists_actL_one_eq_of_mem_Pos h hh
    rw [hmul, hωb, hωb]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hmul]
    simp [mul_assoc]
  · intro x
    unfold fr
    rw [hωb]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hmul]
    simp [actL_one]
end PositivityTheory.KB
