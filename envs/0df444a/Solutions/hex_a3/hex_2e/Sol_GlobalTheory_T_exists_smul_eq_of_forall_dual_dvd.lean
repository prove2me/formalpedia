-- Prove2me | solution 1 for GlobalTheory.T.exists_smul_eq_of_forall_dual_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:29:03.825809+00:00
-- url     : https://prove2.me/submissions/2a930566-695b-4da7-b4d0-c6f07a5c5254

import Mathlib
import Definitions.hex_04.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveDvdOfForallDualDvd
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_cd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveDvdOfForallDualDvdStatement
import Theorems.hex_bb.hex_47.Thm_GlobalTheory_projective_dvd_of_forall_dual_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] [Module.Projective O M] (a : O) (b : M), (∀ φ : Module.Dual O M, a ∣ φ b) → ∃ z, b = a • z := by
  first | exact @GlobalTheory.projective_dvd_of_forall_dual_dvd | exact GlobalTheory.projective_dvd_of_forall_dual_dvd | (intros; apply GlobalTheory.projective_dvd_of_forall_dual_dvd <;> assumption)
end _root_.GlobalTheory.T
