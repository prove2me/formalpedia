-- Prove2me | solution 1 for GlobalTheory.StalkLB.exists_lb_nhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:11.238046+00:00
-- url     : https://prove2.me/submissions/c996b587-a2aa-43d5-8090-472b9ea1686e

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleNhdOfStalkBaseChange
import Theorems.hex_ea.hex_de.Thm_GlobalTheory_LBLimit_exists_lb_of_isLimit
import Theorems.hex_7f.hex_70.Thm_GlobalTheory_StalkLimit_nonempty_isLimit
import Theorems.hex_62.hex_27.Thm_P2M_GlobalTheory_StalkLimit_cone___fst_b63b7be6912f
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.StalkLB
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.StalkLB
theorem _root_.solution : ∀ {S X : Scheme.{0}} [IsLocallyNoetherian S] (h : X ⟶ S) [QuasiCompact h]
    [QuasiSeparated h] (x : S) (N : LB (pullback h (S.fromSpecStalk x))), N.IsLB →
    ∃ W : S.Opens, x ∈ W ∧ ∃ N' : LB ↑(h ⁻¹ᵁ W), N'.IsLB ∧
      ∀ a : pullback h (S.fromSpecStalk x) ⟶ ↑(h ⁻¹ᵁ W),
        a ≫ (h ⁻¹ᵁ W).ι = pullback.fst h (S.fromSpecStalk x) → LBIso (N'.pull a) N := by
  intro S X _ h _ _ x N hN
  have hpb := IsPullback.of_hasPullback h (S.fromSpecStalk x)
  have hlim : IsLimit (GlobalTheory.schemeConeOfFamily (GlobalTheory.StalkLimit.diagram x h)
      (fun V => (GlobalTheory.StalkLimit.cone hpb).π.app V) (fun f => (GlobalTheory.StalkLimit.cone hpb).w f)) :=
    (GlobalTheory.StalkLimit.nonempty_isLimit hpb).some
  have hcpt : ∀ V : GlobalTheory.StalkLimit.AffNhd x, CompactSpace ((GlobalTheory.StalkLimit.diagram x h).obj V) := by
    intro V
    haveI : IsAffine V.1.toScheme := V.2.2
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd h V.1.ι)
  have hqs : ∀ V : GlobalTheory.StalkLimit.AffNhd x,
      QuasiSeparatedSpace ((GlobalTheory.StalkLimit.diagram x h).obj V) := by
    intro V
    haveI : IsAffine V.1.toScheme := V.2.2
    exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd h V.1.ι)
  obtain ⟨j, M, hM, -, hall⟩ := GlobalTheory.LBLimit.exists_lb_of_isLimit (GlobalTheory.StalkLimit.diagram x h)
    (fun V => (GlobalTheory.StalkLimit.cone hpb).π.app V) (fun f => (GlobalTheory.StalkLimit.cone hpb).w f) hlim N hN
  refine ⟨j.1, j.2.1, M.pull (pullbackRestrictIsoRestrict h j.1).inv, pull_isLB hM _, fun a ha => ?_⟩
  refine LBIso.symm (hall _ a (pullbackRestrictIsoRestrict h j.1).inv ?_)
  have hfst : (GlobalTheory.StalkLimit.cone hpb).π.app j ≫ pullback.fst h j.1.ι =
      pullback.fst h (S.fromSpecStalk x) := GlobalTheory.StalkLimit.cone_π_fst hpb j
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackRestrictIsoRestrict_inv_fst, ha, hfst]
  · rw [← cancel_mono j.1.ι]
    simp only [Category.assoc]
    rw [← pullback.condition, pullbackRestrictIsoRestrict_inv_fst_assoc, reassoc_of% ha,
      reassoc_of% hfst]
end GlobalTheory.StalkLB
