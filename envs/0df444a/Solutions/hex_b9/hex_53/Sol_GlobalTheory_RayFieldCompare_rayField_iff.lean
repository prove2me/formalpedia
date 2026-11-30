-- Prove2me | solution 1 for GlobalTheory.RayFieldCompare.rayField_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:14.428033+00:00
-- url     : https://prove2.me/submissions/e3c542fc-b3ee-4e9e-a1dd-e5de37a93762

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Theorems.hex_ec.hex_da.Thm_GlobalTheory_RayFieldCompare_clauses_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayFieldCompare
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K] [NumberField K]
variable (L : Type) [Field L] [NumberField L] [Algebra K L]
namespace GlobalTheory.RayFieldCompare
theorem _root_.solution : GlobalTheory.NT.RayField ↔ GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals.RayField := by
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun 𝔪 =>
    forall_congr' fun _ => exists_congr fun L => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => ?_
  exact ⟨fun ⟨i, h⟩ => ⟨i, (clauses_iff L 𝔪).1 h⟩, fun ⟨i, h⟩ => ⟨i, (clauses_iff L 𝔪).2 h⟩⟩
end GlobalTheory.RayFieldCompare
