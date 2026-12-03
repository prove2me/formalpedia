-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nv_Eplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:17.097891+00:00
-- url     : https://prove2.me/submissions/6e375c61-4822-4c97-a4bf-53edc240257f

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
import Theorems.hex_10.hex_61.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_mul
import Theorems.hex_d5.hex_24.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_add
import Theorems.hex_04.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_sum
import Theorems.hex_cc.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_X
import Theorems.hex_1a.hex_f7.Thm_Formalism_MainNotions_G_Joints_nv_mul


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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (D : BlockData N) {v : BVar N r D.T.t}
    (h1 : v ≠ scalZ N r D.T.t (Fin.last D.T.t)) (h2 : v ≠ scalS N r D.T.t (Fin.last D.T.t))
    (h3 : ∀ c, v ≠ Sum.inl (Fin.castSucc D.uPos, c)) (h4 : ∀ c, v ≠ xiVar N r D.T.t c) :
    v ∉ (D.Eplus O (r := r)).vars := by
  unfold BlockData.Eplus
  exact nv_add (nv_mul (nv_X h1) (nv_X h2)) (nv_sum _ fun c _ => nv_mul (nv_X (h3 c)) (nv_X (h4 c)))
end Formalism.MainNotions.ColumnSystems.Pf
