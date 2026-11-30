-- Prove2me | solution 1 for LateralTheory.E.LeafStalkSmoothClosedPf.stalk_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:41.083008+00:00
-- url     : https://prove2.me/submissions/187b71bc-e266-4d89-b163-b57a845e40a4

import Definitions.hex_5e.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_LeafSmoothOfNormalPf
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_83.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkSmoothClosedPf
import Theorems.hex_ab.hex_51.Thm_LateralTheory_E_LeafStalkSmoothClosedPf_coheight_le_topDim
import Theorems.hex_12.hex_ab.Thm_LateralTheory_E_LeafStalkSmoothClosedPf_stalk_not_isField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order
open LateralTheory LateralTheory.E LateralTheory.E.LeafStalkSmoothClosedPf
namespace LateralTheory.E.LeafStalkSmoothClosedPf
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] (y : X)
    (hn : IsIntegrallyClosed (X.presheaf.stalk y)) (hd : topologicalKrullDim X = 1)
    (hy : y ≠ genericPoint X) : IsDiscreteValuationRing (X.presheaf.stalk y) := by
  have hc : coheight y ≤ 1 := by
    have := (coheight_le_topDim y).trans hd.le
    exact_mod_cast this
  have : Ring.KrullDimLE 1 (X.presheaf.stalk y) := krullDimLE_of_coheight_le hc
  have : Ring.DimensionLEOne (X.presheaf.stalk y) :=
    ⟨fun hp hprime => hprime.isMaximal_of_ne_bot hp⟩
  have : IsDedekindDomain (X.presheaf.stalk y) := {}
  exact ((IsDiscreteValuationRing.TFAE _ (stalk_not_isField y hy)).out 2 0).mp this
end LateralTheory.E.LeafStalkSmoothClosedPf
