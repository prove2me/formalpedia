-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.wv_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:02:22.739672+00:00
-- url     : https://prove2.me/submissions/9523d4ea-5ba1-4992-ad2b-bdb81b85f476

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Theorems.hex_c1.hex_42.Thm_GlobalTheory_CompanionTheory_WaveCurve_norm_wv_le
import Theorems.hex_c2.hex_b0.Thm_GlobalTheory_CompanionTheory_WaveCurve_base_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve
theorem _root_.solution (c : ℝ) {N j : ℕ} (hj : j ≤ 4 * N) (t y : ℝ) :
    ‖wv c N j t y‖ ≤ Real.exp (|t| * Real.sqrt (max (c + 1) 0)) :=
  (norm_wv_le c N j t y).trans (base_le c hj t y)
end GlobalTheory.CompanionTheory.WaveCurve
