-- Prove2me | solution 1 for GlobalTheory.HoloNormed.contDiffAt_two_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:37.503881+00:00
-- url     : https://prove2.me/submissions/2b7597d0-6cd8-4646-a27c-ec615c89e98b

import Mathlib
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
import Definitions.hex_0b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtTwoOfDifferentiableOnOpen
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
open Filter Topology
open GlobalTheory GlobalTheory.HoloNormed
namespace GlobalTheory.HoloNormed
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {W : Set E} {w : E}
    (hW : IsOpen W) (hw : w ∈ W) (hf : DifferentiableOn ℂ f W) : ContDiffAt ℂ 2 f w :=
  (contDiffOn_nat hW 2 hf).contDiffAt (hW.mem_nhds hw)
end GlobalTheory.HoloNormed
