-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.QB.th_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:28:35.280002+00:00
-- url     : https://prove2.me/submissions/7fe8521c-95cc-447a-8a87-1c8431e0e35b

import Definitions.hex_aa.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
import Definitions.hex_36.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_BlockSubstitutionEmbedding
import Theorems.hex_42.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_mAH_C
import Theorems.hex_25.hex_af.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_subY_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf Formalism.MainNotions.flipOneThree.Pf.QB
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf.QB
theorem _root_.solution (K : Type) [Field K] (r : ℕ) (b : Bool) (a : K) : th K r b (C a) = C (C a) := by
  rw [th, AlgHom.comp_apply, subY_C, mAH_C, algHom_C, algebraMap_eq]
end Formalism.MainNotions.flipOneThree.Pf.QB
