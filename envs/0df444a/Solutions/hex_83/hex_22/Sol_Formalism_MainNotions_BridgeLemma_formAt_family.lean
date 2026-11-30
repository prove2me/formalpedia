-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.formAt_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:26:01.573468+00:00
-- url     : https://prove2.me/submissions/317efa79-c2b0-4c41-9716-07a8321c1a4d

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_f3.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LocalFormOfHypotheses
import Theorems.hex_56.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_local_form_of_hypotheses
import Theorems.hex_cc.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_ownEv_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (Cg cb Cu cT CT C0 : ℝ) (hR : PX.RanksF Fm C0 Cg cb Cu cT CT) (hL : VanishingOnXAndXPlusMass.Conclusion3Family Fm)
    (hW : VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient Fm Cg cb Cu cT CT C0) :
    OwnEv Fm fun C' Cl x i => Hyp0 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 →
      ∀ u, UnitaryVolumeMass.FormAt (Fm.D x i) u := by
  obtain ⟨a, ha⟩ := hR
  obtain ⟨b, hb⟩ := hW
  refine ownEv_intro Fm (max a b) (fun x hx hx1 i h u => ?_)
  exact local_form_of_hypotheses _ _ h (ha x (le_trans (le_max_left _ _) hx) i ⟨h.2.1, h.1, h.2.2⟩)
    (fun u => hL x hx1 i u) (hb x (le_trans (le_max_right _ _) hx) i) u
end Formalism.MainNotions.BridgeLemma
