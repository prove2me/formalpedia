-- Prove2me | solution 1 for GlobalTheory.Core.Diag.sDiagOn_of_sDiagAtLed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:33:48.544029+00:00
-- url     : https://prove2.me/submissions/8a0f11c7-2abc-4162-9c24-d7fba241fce2

import Mathlib
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagAtScale
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Theorems.hex_79.hex_d1.Thm_GlobalTheory_Core_Diag_gammaRange_of_sizeHypotheses
import Theorems.hex_63.hex_da.Thm_GlobalTheory_Core_Diag_hd_of_window
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag
namespace GlobalTheory.Core.Diag
theorem _root_.solution {c : ℝ} (h : SDiagAtLed c) (S : Set ℝ) : SDiagOn S c := by
  intro Cg cb Cu cT CT h1 h2
  obtain ⟨CD, hC, thr, H⟩ := h Cg cb Cu cT CT h1 h2
  exact ⟨CD, hC, thr, fun C0 _ C' Cl p q D large₂ g t h0 tf =>
    H C' Cl p q D large₂.sc.L ⟨large₂, rfl⟩ (gammaRange_of_sizeHypotheses g h0.1) t (hd_of_window h0 tf)⟩
end GlobalTheory.Core.Diag
