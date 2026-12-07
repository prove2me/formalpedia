-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.Ks_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:35:36.22587+00:00
-- url     : https://prove2.me/submissions/71fff0be-b2ab-44c3-9049-22eeed642f4a

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
import Theorems.hex_dc.hex_34.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Kf_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB
namespace GlobalTheory.CompanionTheory.ParsC.GaussB
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) (v : ℂ) : Integrable (fun w : ℂ => Kf (ε • (w - v))) :=
  (Kf_int.comp_smul hε.ne').comp_sub_right v
end GlobalTheory.CompanionTheory.ParsC.GaussB
