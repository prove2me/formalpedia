-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kS_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:46:52.898627+00:00
-- url     : https://prove2.me/submissions/8dc101be-d93c-44d1-8907-bfc7db6eb58d

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Theorems.hex_c6.hex_be.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_powX
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) :
    kSkey O X j i ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (dgKS X j i) := by
  rw [mem_Pol_iff]
  intro l
  unfold kSkey
  refine IsWeightedHomogeneous.sum _ _ _ (fun a _ => ?_)
  exact wh_powX (K := KK O) (wL X l) ((topStart X j, true), a) ((topOdd X j i, false), a)
    (X.p ^ (segDists X.TT j).get i)
end Formalism.MainNotions.ColumnSystems.Pf
