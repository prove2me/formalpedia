-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.natLog_le_logb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:10:47.752506+00:00
-- url     : https://prove2.me/submissions/66ad095a-ef37-4aad-8a03-3dbb7ff5b848

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_62.hex_b0.Def_Formalism_PadicSubsetSums_StableGradedCounts_LiftingTheExponent
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_d9.hex_cd.Def_Formalism_PadicSubsetSums_StableGradedCounts_PadicValCardGL
import Definitions.hex_57.hex_4a.Def_Formalism_PadicSubsetSums_StableGradedCounts_DividedPowerCoeffValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Polynomial TensorProduct
namespace Formalism.IrreducibleCountingLemmas.WindowSums
theorem _root_.solution (l n : ℕ) (hl : 2 ≤ l) (hn : 1 ≤ n) : (Nat.log l n : ℝ) ≤ Real.logb l n := by
  have h1 : (l : ℝ) ^ (Nat.log l n) ≤ n := by exact_mod_cast Nat.pow_log_le_self l (by omega)
  have hl' : (1 : ℝ) < l := by exact_mod_cast hl
  rw [Real.le_logb_iff_rpow_le hl' (by exact_mod_cast hn), Real.rpow_natCast]
  exact h1
end Formalism.IrreducibleCountingLemmas.WindowSums
