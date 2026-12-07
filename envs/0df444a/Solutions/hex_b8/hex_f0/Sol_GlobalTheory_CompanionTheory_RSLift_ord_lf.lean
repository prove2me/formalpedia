-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.ord_lf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:07:48.908613+00:00
-- url     : https://prove2.me/submissions/882a4363-5baf-4285-bdc6-1691d61100f2

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_c5.hex_54.Thm_GlobalTheory_CompanionTheory_RSLift_ord_of_unit
import Theorems.hex_40.hex_8b.Thm_GlobalTheory_CompanionTheory_RSLift_unit_at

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
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution {d : 𝔸fˣ} (hd : d ∈ IdeleGroup.finiteLevel 0) (v : Pl) : ord (lf v d : Qv v) = 0 :=
  ord_of_unit v (lf v d) (unit_at hd v).1 (unit_at hd v).2
end GlobalTheory.CompanionTheory.RSLift
