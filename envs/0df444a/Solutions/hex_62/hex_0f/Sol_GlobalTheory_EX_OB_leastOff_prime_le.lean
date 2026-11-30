-- Prove2me | solution 1 for GlobalTheory.EX.OB.leastOff_prime_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:41:56.133146+00:00
-- url     : https://prove2.me/submissions/722486aa-39b1-42a0-8852-f41fe647994b

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_85.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHcParamOfCode
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_87.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSmallPrimeOff
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.OB
namespace GlobalTheory.EX.OB
theorem _root_.solution {K : ℕ} (hK : 0 < K) : (leastOff K).Prime ∧ leastOff K ≤ K + 1 := by
  have hp : (K + 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hm : (K + 1).minFac ∈ {r : ℕ | r.Prime ∧ ¬ r ∣ K} := by
    refine ⟨hp, fun h => hp.one_lt.ne' ?_⟩
    exact Nat.dvd_one.1 ((Nat.dvd_add_right h).1 (Nat.minFac_dvd _))
  exact ⟨(Nat.sInf_mem ⟨_, hm⟩).1, (Nat.sInf_le hm).trans (Nat.minFac_le (by omega))⟩
end GlobalTheory.EX.OB
