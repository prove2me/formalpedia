-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.subMapP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:19:46.053523+00:00
-- url     : https://prove2.me/submissions/db404bbc-82a9-4e22-908e-ad5c5d214461

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
import Theorems.hex_62.hex_91.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_subY_X_some
import Theorems.hex_c6.hex_0a.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_subY_X_none
import Theorems.hex_78.hex_d4.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_subY_C
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : SubMapP := by
  intro A B _ _ φ r v
  have h : ((subY B r).toRingHom.comp (map φ)) = ((map (map φ)).comp (subY A r).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show subY B r (map φ (C a)) = map (map φ) (subY A r (C a))
      rw [map_C, qa_subY_C, qa_subY_C, map_C, map_C]
    · intro w
      show subY B r (map φ (X w)) = map (map φ) (subY A r (X w))
      rw [map_X]
      cases hm : midOf w.2 with
      | none => rw [qa_subY_X_none w hm, qa_subY_X_none w hm, map_X]
      | some j =>
        rw [qa_subY_X_some w j hm, qa_subY_X_some w j hm, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_C, map_X, map_X]
  exact RingHom.congr_fun h v
end Formalism.MainNotions.flipOneThree.Pf
