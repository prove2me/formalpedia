-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellSec_mul_a341c180bc42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:44:32.285127+00:00
-- url     : https://prove2.me/submissions/dbfb363b-c14c-4542-bcaf-8fee9e2f54e1

import Mathlib
import Definitions.hex_bb.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideBis
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
import Definitions.hex_04.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalNeZeroOfMemCellMon
import Theorems.hex_9b.hex_55.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_mul__173b2eaedcda
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver chartRingOver cellMon)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
theorem _root_.solution (y : (Σ k, ι k) → Ω) {γ δ : K → ℤ} {B : ∀ k, Finset (ι k)} {a b : Ω}
    (ha : a ∈ cellSec S y γ B) (hb : b ∈ cellSec S y δ B) : a * b ∈ cellSec S y (γ + δ) B := by
  unfold cellSec at ha hb ⊢
  split_ifs at ha hb ⊢ with h
  · have hab := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_mono ?_ hab
    rintro z ⟨u, ⟨g, t, c, ht, htc, hc, hg, rfl⟩, v, ⟨g', t', c', ht', htc', hc', hg', rfl⟩, rfl⟩
    refine ⟨g * g', t * t', c + c', mul_mem ht ht', isMultiHomog_mul' htc htc', fun k => ?_, ?_, ?_⟩
    · have := hc k
      have := hc' k
      simp only [Pi.add_apply, Nat.cast_add]
      omega
    · convert isMultiHomog_mul' hg hg' using 1
      funext k
      have := hc k
      have := hc' k
      simp only [Pi.add_apply, Nat.cast_add]
      omega
    · simp only [map_mul]
      rw [div_mul_div_comm]
  · rw [Submodule.mem_bot] at ha
    rw [ha, zero_mul]
    exact Submodule.zero_mem _
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
