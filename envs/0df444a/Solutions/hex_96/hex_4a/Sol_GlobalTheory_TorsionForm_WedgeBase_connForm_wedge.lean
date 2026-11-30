-- Prove2me | solution 1 for GlobalTheory.TorsionForm.WedgeBase.connForm_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:57:43.071714+00:00
-- url     : https://prove2.me/submissions/98740cc1-8faa-47f4-9e28-d98a0bf770a2

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeOfLt
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_68.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommute
import Theorems.hex_e2.hex_1c.Thm_GlobalTheory_TorsionForm_WedgeBase_wedge_sum
import Theorems.hex_93.hex_7a.Thm_GlobalTheory_TorsionForm_WedgeBase_wedge_neg
import Theorems.hex_95.hex_7c.Thm_GlobalTheory_TorsionForm_Pullback_wedge_anticomm
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_TorsionForm_Pullback_wedge_smul
import Theorems.hex_69.hex_28.Thm_GlobalTheory_TorsionForm_contr_wedge_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.WedgeBase
variable {m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.WedgeBase
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (b v : E) (k : Fin (n + n + g))
    (hk : ∀ a, k ≠ dzb n a) (w : Ext (n + n + g)) :
    connForm τ b v (wedge k w) = wedge k (connForm τ b v w) := by
  unfold connForm
  rw [wedge_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [wedge_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [GlobalTheory.TorsionForm.Pullback.wedge_smul, contr_wedge_of_ne (hk a).symm, wedge_neg,
    GlobalTheory.TorsionForm.Pullback.wedge_anticomm (dzb n c) k, neg_neg]
end GlobalTheory.TorsionForm.WedgeBase
