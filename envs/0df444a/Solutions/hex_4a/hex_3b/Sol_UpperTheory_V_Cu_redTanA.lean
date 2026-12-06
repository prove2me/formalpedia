-- Prove2me | solution 1 for UpperTheory.V.Cu.redTanA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:57:47.269712+00:00
-- url     : https://prove2.me/submissions/4dca0dfd-45b6-485f-b709-2dad0978fcd0

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_97.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanFlow
import Definitions.hex_a8.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PRedTanA
import Theorems.hex_0b.hex_83.Thm_UpperTheory_V_Cu_ReductionTangentLimit_limRA
import Theorems.hex_35.hex_b3.Thm_UpperTheory_V_Cu_ReductionTangentLimit_limA
import Theorems.hex_d8.hex_dc.Thm_UpperTheory_V_Cu_ReductionTangentLimit_gsp_A
import Theorems.hex_74.hex_c5.Thm_UpperTheory_V_Cu_ReductionTangentLimit_characters_agree_at_local_of_typeA
import Theorems.hex_2d.hex_64.Thm_UpperTheory_V_Cu_ReductionTangentLimit_oneOddA
import Theorems.hex_41.hex_d7.Thm_UpperTheory_V_Cu_ReductionTangentLimit_rank_A
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_f8.hex_63.Thm_UpperTheory_V_Ws_Fr_span_Tan
import Theorems.hex_07.hex_45.Thm_UpperTheory_V_Ws_tan_flow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Cu
namespace UpperTheory.V.Cu
theorem _root_.solution : RedTanA := by
  intro O Γ _ _ _ _ _ _ Φ k _ a hok d C hb c hc hA S hS h hs
  have hm : ∀ i j, i ≠ j → wt i j ∈ aA → (![0, 0, 1, 1] : Fin 4 → ℤ) j < ![0, 0, 1, 1] i := by decide
  rw [Fr.span_Tan]
  exact le_trans
    (tan_flow Φ S c (ReductionTangentLimit.cA Φ a fun v => c.n v 1 0) ![0, 0, 1, 1] (by unfold Symp; decide)
      (ReductionTangentLimit.limRA hc.res hA.1 hm) fun v => ReductionTangentLimit.limA (hc.pair.low v))
    (ReductionTangentLimit.rank_A Φ a hok d C hb S (ReductionTangentLimit.cA Φ a fun v => c.n v 1 0) rfl
      (fun v => ReductionTangentLimit.gsp_A (c.n v 1 0))
      (ReductionTangentLimit.oneOddA Φ a hok (fun v => c.n v 1 0) hA.2 (ReductionTangentLimit.characters_agree_at_local_of_typeA hc.pair hc.res hA) S hS h))
end UpperTheory.V.Cu
