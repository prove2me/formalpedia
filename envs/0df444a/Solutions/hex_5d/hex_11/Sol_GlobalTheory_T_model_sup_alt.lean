-- Prove2me | solution 1 for GlobalTheory.T.model_sup_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:17:38.123601+00:00
-- url     : https://prove2.me/submissions/2135246a-ebcd-4fdc-9eba-059dd10d3a14

import Mathlib
import Definitions.hex_75.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSup
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_18.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSupStatement
import Theorems.hex_12.hex_40.Thm_GlobalTheory_Models_SupModel_model_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) (A : Ob k G) (N N' : Lats k n A.m), M.Model A N → M.Model A N' → M.Model A (fun i => N i ⊔ N' i) := by
  first | exact @GlobalTheory.Models.SupModel.model_sup | exact GlobalTheory.Models.SupModel.model_sup | (intros; apply GlobalTheory.Models.SupModel.model_sup <;> assumption)
end _root_.GlobalTheory.T
