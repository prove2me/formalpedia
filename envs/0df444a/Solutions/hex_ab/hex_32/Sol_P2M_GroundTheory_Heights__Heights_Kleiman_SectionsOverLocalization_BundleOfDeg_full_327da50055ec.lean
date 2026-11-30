-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BundleOfDeg_full_327da50055ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:09:06.875532+00:00
-- url     : https://prove2.me/submissions/e32a7fdd-e844-4e43-b5c2-d84b9cc3d4e9

import Mathlib
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_73.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqBundle
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Theorems.hex_6a.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_genInv_add_baseDeg_59eeac072240
import Theorems.hex_3f.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_overRing_self_099277069d2f
import Theorems.hex_e2.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ofSecond_sub_single_98658a9c018f
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_99.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secs_iff_f187cd14b5e6
import Theorems.hex_a7.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_mem_twist_twistSys_iff_89a1717ba8b8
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
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace BundleOfDeg
theorem _root_.solution : BundleOfDeg.Statement := by
  intro S _ K _ _ ι _ Ω _ _ y k₀ N e hy β
  refine ⟨TranslateEq.ofSecond (bundleOfDeg (e := e) hy β), fun c => ?_⟩
  set x := baseVec y k₀ e with hx
  ext t
  rw [mem_secs_iff]
  simp only [secOver, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulRight_apply,
    Subalgebra.mem_toSubmodule]
  have key : ∀ i (hi : x i ≠ 0),
      t ∈ ((TranslateEq.ofSecond (bundleOfDeg (e := e) hy β)).twist (Kleiman.twistSys S x c)).sub
          (Kleiman.singleChart hi) ↔
        ∀ d : ∀ k, ι k, (∀ k, y ⟨k, d k⟩ ≠ 0) →
          x i ^ (-c) * t * genInv y β d ∈ overRing (S := S) y k₀ e d i := by
    intro i hi
    rw [TranslateEq.mem_twist_twistSys_iff (TranslateEq.ofSecond (bundleOfDeg (e := e) hy β)).toSubSystem c
      (Kleiman.singleChart hi) (Finset.mem_singleton_self i)]
    change _ ↔ x i ^ (-c) * t ∈ (bundleOfDeg (e := e) hy β).lat i
    rw [← ofSecond_sub_single (bundleOfDeg (e := e) hy β) hi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have : x i ^ (-c) * x i ^ c • u = u := by
        rw [smul_eq_mul, zpow_neg, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero c hi), one_mul]
      rw [this]
      exact hu
    · intro h
      refine ⟨_, h, ?_⟩
      rw [smul_eq_mul, zpow_neg, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero c hi), one_mul]
  constructor
  · intro h d hd
    have hxe : x (e (d k₀)) = y ⟨k₀, d k₀⟩ := by simp [hx, IndefiniteRowSideFullHecke.Kleiman2.blockVec]
    have hi : x (e (d k₀)) ≠ 0 := by rw [hxe]; exact hd k₀
    have h1 := (key _ hi).mp (h _ hi) d hd
    rw [overRing_self, hxe] at h1
    change t * genInv y (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) d ∈ _
    rw [genInv_add_baseDeg β c hd]
    convert h1 using 1
    ring
  · intro h i hi
    rw [key]
    intro d hd
    have h1 := h d hd
    change t * genInv y (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) d ∈ _ at h1
    rw [genInv_add_baseDeg β c hd] at h1
    have hyd : y ⟨k₀, d k₀⟩ ≠ 0 := hd k₀
    have hu : (y ⟨k₀, d k₀⟩ / x i) ^ c ∈ overRing (S := S) y k₀ e d i := by
      refine zpow_mem_of_inv_mem _ ?_ ?_ c
      · have : y ⟨k₀, d k₀⟩ / x i = x (e (d k₀)) / x i := by simp [hx, IndefiniteRowSideFullHecke.Kleiman2.blockVec]
        rw [this]
        exact chartRing_le_overRing d i (ReciprocityTheory.ChartRestriction.G.Geo.div_mem_chartRing x i _)
      · rw [inv_div]
        exact chartRingOver_le_overRing d i (div_mem_chartRingOver d k₀ (e.symm i))
    have heq : x i ^ (-c) * t * genInv y β d =
        (y ⟨k₀, d k₀⟩ / x i) ^ c * (t * (genInv y β d * y ⟨k₀, d k₀⟩ ^ (-c))) := by
      rw [div_zpow, zpow_neg, zpow_neg]
      field_simp
    rw [heq]
    exact mul_mem hu (chartRingOver_le_overRing d i h1)
end BundleOfDeg
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
