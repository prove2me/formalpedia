-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.lift_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:45:02.55162+00:00
-- url     : https://prove2.me/submissions/dce76a1f-a1de-48d2-abee-074c74e222b1

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_70.hex_b4.Thm_GlobalTheory_CompanionTheory_RSLift_eta_one
import Theorems.hex_0e.hex_87.Thm_GlobalTheory_CompanionTheory_RSLift_lift_apply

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
variable (χ : DirichletCharacter ℂ N)
variable {χ} {A : GL (Fin 2) ℝ → ℂ}
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution (hA : Auto χ A) {x : GL (Fin 2) ℝ} (hx : 0 < x.det.val) :
    lift χ A (realEmb x) = A x := by
  have := lift_apply hA 1 hx (one_mem (Gamma0Level N))
  rwa [map_one, map_one, one_mul, mul_one, eta_one, mul_one] at this
end GlobalTheory.CompanionTheory.RSLift
