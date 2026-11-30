-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreModel_full_e317b8aea91d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:45:27.969469+00:00
-- url     : https://prove2.me/submissions/c6a5bd3d-c1fb-4574-876e-d5b444024392

import Mathlib
import Definitions.hex_00.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailMore
import Definitions.hex_86.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DominationDegreeFormOfReading
import Definitions.hex_c2.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreCoordNeZeroIff
import Theorems.hex_b6.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreCoord_ne_zero_iff_18204be8cc08
import Theorems.hex_b5.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_segreCoord_6830fdd503b6
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_17.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_reindex_26721e83766b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SegreModel
theorem _root_.solution : SegreModel.Statement := by
  intro K _ _ ι _ _ Ω _ y hy
  classical
  choose c₀ hc₀ using hy
  have hpos : 0 < Fintype.card (∀ k, ι k) := Fintype.card_pos_iff.mpr ⟨c₀⟩
  let e : (∀ k, ι k) ≃ Fin (Fintype.card (∀ k, ι k) - 1 + 1) :=
    (Fintype.equivFin _).trans (finCongr (by omega))
  refine ⟨Fintype.card (∀ k, ι k) - 1, e, segreCoord y ∘ e.symm, fun c => by simp [segreCoord], ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 (e c₀)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] at h1
    exact (segreCoord_ne_zero_iff y c₀).mpr hc₀ h1
  · intro R _ _
    exact (sameModel_segreCoord R y).trans (sameModel_reindex R (segreCoord y) e)
end SegreModel
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
