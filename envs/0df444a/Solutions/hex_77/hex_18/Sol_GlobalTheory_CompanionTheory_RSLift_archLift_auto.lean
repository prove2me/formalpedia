-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.archLift_auto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:04:05.500327+00:00
-- url     : https://prove2.me/submissions/d36a9aa1-9cea-4967-8a78-887a1d423b38

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_1a.hex_8e.Thm_GlobalTheory_CompanionTheory_RSLift_form_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.AdelicGLn
open CongruenceSubgroup
open scoped NumberField.AdeleRing ValuativeRel MatrixGroups ModularForm Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLift
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable (N : ℕ) [NeZero N]
variable {N}
variable {k : ℕ} {χ : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) (k : ℤ)} {a : ℕ → ℂ}
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution (hf : IsForm k N χ f a) : Auto χ (archLift (k : ℤ) (f : UpperHalfPlane → ℂ)) := by
  intro s hs h hpos
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ s * h).det.val = h.det.val := by
    rw [map_mul, Matrix.SpecialLinearGroup.det_mapGL, one_mul]
  have hne : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ s) ((h • UpperHalfPlane.I : UpperHalfPlane) : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  have hA : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ s) ((h • UpperHalfPlane.I : UpperHalfPlane) : ℂ) ^ (k : ℤ) *
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ s) ((h • UpperHalfPlane.I : UpperHalfPlane) : ℂ) ^ (-(k : ℤ)) = 1 := by
    rw [← zpow_add₀ hne, add_neg_cancel, zpow_zero]
  rw [archLift, archLift, hdet, mul_smul, form_apply hf hs, denom_mul_of_det_pos _ hpos, mul_zpow]
  linear_combination (χ ((s 1 1 : ℤ) : ZMod N) * (Real.sqrt h.det.val : ℂ) ^ (k : ℤ) * f (h • UpperHalfPlane.I) *
    UpperHalfPlane.denom h (UpperHalfPlane.I : ℂ) ^ (-(k : ℤ))) * hA
end GlobalTheory.CompanionTheory.RSLift
