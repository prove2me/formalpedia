-- Prove2me | solution 1 for GlobalTheory.QTw.RescTest.laws_of_qpinU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:57.017591+00:00
-- url     : https://prove2.me/submissions/23d08d64-5ef5-42e3-8f40-fff9c67ce6d6

import Mathlib
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RescOne
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HandBFSmul
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombSmulLeft
import Theorems.hex_f7.hex_28.Thm_GlobalTheory_QTw_RescTest_root_ne
import Theorems.hex_d3.hex_f2.Thm_GlobalTheory_QTw_RescTest_qpin_free
import Theorems.hex_cc.hex_e3.Thm_GlobalTheory_QTw_RescTest_qlast_resc
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_QTw_RescTest_qlaw_resc
import Theorems.hex_a0.hex_1f.Thm_GlobalTheory_QTw_RescTest_qfin_resc
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.QPl GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QTw GlobalTheory.QTw.RescTest
variable {D : D7} {c : Comm D} {t : Tup c}
namespace GlobalTheory.QTw.RescTest
theorem _root_.solution (v : VCom c) (H : ∀ w : VTup t, QPin v w → QLaw v w ∧ QLast v w ∧ QFin v w) (w : VTup t)
    (h : QPinU v w) : QLaw v w ∧ QLast v w ∧ QFin v w := by
  obtain ⟨w₀, s, hs, h, rfl⟩ := h
  exact ⟨qlaw_resc v _ s (fun j α => root_ne (hs j α)) (H _ (qpin_free h)).1,
    qlast_resc v _ s (fun j α => root_ne (hs j α)) (H _ (qpin_free h)).2.1, qfin_resc v _ s (H _ h).2.2⟩
end GlobalTheory.QTw.RescTest
