-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.cls_split_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:00:37.367157+00:00
-- url     : https://prove2.me/submissions/fd3d82e2-acd5-4fe4-a588-d3916f32b16b

import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Theorems.hex_42.hex_20.Thm_Formalism_BasicNotions_primeClass_eq_splitK_iff
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {p : ℕ} (h2 : p ∉ H.small) (hq : p ≠ H.q) (hd : p ≠ H.d)
    (hj : jacobiSym (-(H.d : ℤ)) p = 1) : H.cls p = .splitK :=
  (primeClass_eq_splitK_iff _).2 ⟨h2, hq, hd, hj⟩
end Formalism.MainNotions.Inhab
