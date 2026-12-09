-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.IsFac.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:41:43.732612+00:00
-- url     : https://prove2.me/submissions/abca3f09-852f-4374-bbaa-a6d57b854848

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_87.hex_05.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWj_one
import Theorems.hex_13.hex_fc.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_one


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
namespace IsFac
theorem _root_.solution (w : O) : IsFac (X := X) w (1 : RHH O X) 0 1 where
  inA := (inA_iff_wj w).2 (inWj_one w)
  ord := fun g _ => by
    unfold InWjRg
    rw [map_one]
    exact inWj_one w
  sym := by
    rw [map_one, pow_zero, one_smul, sub_self]
    exact (wjSub w _).zero_mem
  sgInt := (inA_iff_wj w).2 (inWj_one w)
end IsFac
end Formalism.MainNotions.ColumnSystems.Pf
