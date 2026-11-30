-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.dz_add_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:23:52.151594+00:00
-- url     : https://prove2.me/submissions/9741fa90-9014-495f-8f04-05bfab83757e

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {s t : Pt E g → Ext (n + n + g)} {P : Pt E g}
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (hs : DifferentiableAt ℝ s P) (ht : DifferentiableAt ℝ t P) (v : Pt E g) :
    d10 (fun Q => s Q + t Q) P v = d10 s P v + d10 t P v := by
  simp only [d10, fderiv_fun_add hs ht, ContinuousLinearMap.add_apply]; module
end GlobalTheory.TorsionForm.Pullback
