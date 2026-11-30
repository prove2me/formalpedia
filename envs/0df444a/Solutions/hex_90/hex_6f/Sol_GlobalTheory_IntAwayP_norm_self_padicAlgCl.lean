-- Prove2me | solution 1 for GlobalTheory.IntAwayP.norm_self_padicAlgCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:40:27.038882+00:00
-- url     : https://prove2.me/submissions/0a2b7a4e-21ed-4141-a3ae-dba292e46d62

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_85.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityFromPadicNormBound
import Definitions.hex_74.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingPadicAlgClPlace
import Definitions.hex_c9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormsAndIntegrality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.IntAwayP
namespace GlobalTheory.IntAwayP
theorem _root_.solution (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at this
  rw [this, Padic.norm_p]
end GlobalTheory.IntAwayP
