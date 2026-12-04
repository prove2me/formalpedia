-- Prove2me | solution 1 for GlobalTheory.PSer.exists_flEquiv_untilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:03.761805+00:00
-- url     : https://prove2.me/submissions/2d632685-718f-49b0-99be-384f517f0faa

import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltIntegersCpEquivCompatibleUntilt
import Theorems.hex_b1.hex_08.Thm_GlobalTheory_PSer_coe_ocEquiv
import Theorems.hex_3c.hex_c3.Thm_GlobalTheory_PSer_flEquiv_apply
import Theorems.hex_c1.hex_75.Thm_GlobalTheory_PSer_untilt_flTo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.PSer
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∃ e : Fl l ≃+* PreTilt (GroundTheory.PAdicHodge.normInteger ℂ_[l]) l,
    ∀ x : Fl l, ((PreTilt.untilt (e x) : GroundTheory.PAdicHodge.normInteger ℂ_[l]) : ℂ_[l]) = sh x := by
  intro l _
  refine ⟨flEquiv l, fun x => ?_⟩
  rw [flEquiv_apply, untilt_flTo, coe_ocEquiv]
  rfl
end GlobalTheory.PSer
