-- Prove2me | solution 1 for GlobalTheory.IntegralNormAlgebraMap.norm_algebraMap_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:42:40.790147+00:00
-- url     : https://prove2.me/submissions/affeeda0-99e2-4cbe-b0c7-dcdd0fbe8add

import Mathlib
import Definitions.hex_3f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormAlgebraMap
namespace GlobalTheory.IntegralNormAlgebraMap
theorem _root_.solution {l : ℕ} [Fact (Nat.Prime l)] (a : ℤ_[l]) :
    ‖algebraMap ℤ_[l] (PadicAlgCl l) a‖ ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (PadicAlgCl l), norm_algebraMap']
  exact a.2
end GlobalTheory.IntegralNormAlgebraMap
