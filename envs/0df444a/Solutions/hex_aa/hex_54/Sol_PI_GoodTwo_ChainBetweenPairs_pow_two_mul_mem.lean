-- Prove2me | solution 1 for PI.GoodTwo.ChainBetweenPairs.pow_two_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:58.925324+00:00
-- url     : https://prove2.me/submissions/9e324399-08b5-49f8-b112-d59e79b7d9cd

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_f8.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPA
import Definitions.hex_5c.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPB
import Theorems.hex_df.hex_a4.Thm_PI_GoodTwo_ChainBetweenPairs_int_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.GoodTwo PI.GoodTwo.ChainBetweenPairs
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.F (scalePair MulStable)
namespace PI.GoodTwo.ChainBetweenPairs
theorem _root_.solution (L : PeriodPair) (i : ℕ) {z : ℂ} (hz : z ∈ L.lattice) :
    (2 : ℂ) ^ i * z ∈ L.lattice := by
  have h := int_mul_mem L (2 ^ i) hz
  push_cast at h
  exact h
end PI.GoodTwo.ChainBetweenPairs
