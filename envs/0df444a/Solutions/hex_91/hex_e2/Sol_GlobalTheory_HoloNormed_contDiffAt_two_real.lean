-- Prove2me | solution 1 for GlobalTheory.HoloNormed.contDiffAt_two_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:55.460374+00:00
-- url     : https://prove2.me/submissions/5aca9e4c-be87-4f47-9425-6fc0711ff329

import Mathlib
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
import Theorems.hex_04.hex_a6.Thm_GlobalTheory_HoloNormed_contDiffOn_nat
import Theorems.hex_fa.hex_0e.Thm_GlobalTheory_SCV_contDiffOn_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Set Filter
open scoped Topology ContDiff
open GlobalTheory GlobalTheory.HoloNormed
namespace GlobalTheory.HoloNormed
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : DifferentiableOn ℂ f U) {z : E}
    (hz : z ∈ U) : ContDiffAt ℝ 2 f z :=
  ((contDiffOn_nat hU 2 hf).contDiffAt (hU.mem_nhds hz)).restrict_scalars ℝ
end GlobalTheory.HoloNormed
