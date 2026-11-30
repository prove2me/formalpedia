-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_genInv_add_baseDeg_59eeac072240
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:53:36.441202+00:00
-- url     : https://prove2.me/submissions/a6f1f5f1-da9b-48b8-820e-302bad817870

import Mathlib
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_73.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqBundle
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω]
variable (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
variable {y k₀ e}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (β : K → ℤ) (c : ℤ) {d : ∀ k, ι k} (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) :
    genInv y (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) d = genInv y β d * y ⟨k₀, d k₀⟩ ^ (-c) := by
  unfold genInv
  have h : ∀ k, y ⟨k, d k⟩ ^ (-(β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) k) =
      y ⟨k, d k⟩ ^ (-β k) * y ⟨k, d k⟩ ^ (-(c * IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀ k)) := by
    intro k
    rw [← zpow_add₀ (hd k)]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.prod_congr rfl fun k _ => h k, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single k₀]
  · simp [IndefiniteRowSideFullHecke.Kleiman2.baseDeg]
  · intro k _ hk
    simp [IndefiniteRowSideFullHecke.Kleiman2.baseDeg, Pi.single_apply, hk]
  · simp
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
