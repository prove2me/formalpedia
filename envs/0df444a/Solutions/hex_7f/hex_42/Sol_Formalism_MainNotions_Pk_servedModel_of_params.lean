-- Prove2me | solution 1 for Formalism.MainNotions.Pk.servedModel_of_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:18:51.230776+00:00
-- url     : https://prove2.me/submissions/333a7987-1490-4d9c-8d12-88d9b8ab5de8

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Definitions.hex_ad.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLw
import Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
import Theorems.hex_40.hex_3b.Thm_Formalism_BasicNotions_gIdx_of_cand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}
namespace Formalism.MainNotions.Pk
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (X : G.Inst D L) (K : G.Consts)
    (h3 : 3 ≤ L.sc.x ^ (L.sc.ez / 5)) : WeightDegreeSizes.ServedHasModel X K := by
  intro u w hw hVV
  have hc : G.Cand D L K (D.what₂.places.resChar w) := by
    by_contra hn
    apply hVV
    unfold G.VV
    rw [if_neg (fun h => hn h.1)]
  exact gIdx_of_cand P K h3 u _ hc hw
end Formalism.MainNotions.Pk
