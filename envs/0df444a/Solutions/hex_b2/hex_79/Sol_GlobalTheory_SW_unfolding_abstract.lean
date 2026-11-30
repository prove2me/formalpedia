-- Prove2me | solution 1 for GlobalTheory.SW.unfolding_abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:38.985024+00:00
-- url     : https://prove2.me/submissions/d83d8fe0-f6fc-4bb5-b8db-cca0af7f4f65

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableTsumOfSummableIntegralNorm
import Theorems.hex_f0.hex_d2.Thm_GlobalTheory_SW_integrable_tsum_of_summable_integral_norm
import Theorems.hex_95.hex_70.Thm_GlobalTheory_SW_hasSum_setIntegral_of_ae_existsUnique
import Theorems.hex_bb.hex_3d.Thm_GlobalTheory_SW_setIntegral_smul_of_measurePreserving
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (Γ I Y : Type) [Group Γ] [Countable Γ] [Countable I] [MeasurableSpace Y] [MulAction Γ I] [MulAction Γ Y] (ν : Measure Y) [SFinite ν], (∀ γ : Γ, MeasurePreserving (fun y : Y => γ • y) ν ν) → ∀ D : I → Set Y, (∀ i, MeasurableSet (D i)) → (∀ i, ∀ᵐ y ∂ν, ∃! γ : Γ, γ • y ∈ D (γ • i)) → ∀ f : I → Y → ℂ, (∀ i, Integrable (f i) ν) → Summable (fun i => ∫ y, ‖f i y‖ ∂ν) → (∀ i, IntegrableOn (fun y => ∑' γ : Γ, f (γ • i) (γ • y)) (D i) ν) ∧ Summable (fun i => ∫ y in D i, ‖∑' γ : Γ, f (γ • i) (γ • y)‖ ∂ν) ∧ ∑' i, ∫ y in D i, ∑' γ : Γ, f (γ • i) (γ • y) ∂ν = ∑' i, ∫ y, f i y ∂ν := by
  intro Γ I Y _ _ _ _ _ _ ν _ hν D hD hcov f hf hs

  have hSm : ∀ (j : I) (δ : Γ), MeasurableSet ((fun y : Y => δ • y) ⁻¹' D (δ • j)) :=
    fun j δ => (hν δ).measurable (hD _)
  have hP : ∀ (j : I) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Y → E),
      Integrable g ν →
      HasSum (fun δ : Γ => ∫ y in (fun y : Y => δ • y) ⁻¹' D (δ • j), g y ∂ν) (∫ y, g y ∂ν) :=
    fun j E _ _ g hg => hasSum_setIntegral_of_ae_existsUnique ν
      (fun δ : Γ => (fun y : Y => δ • y) ⁻¹' D (δ • j)) (hSm j) (hcov j) g hg

  have hmove : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : I) (δ : Γ) (g : Y → E),
      ∫ y in D (δ • j), g (δ⁻¹ • y) ∂ν = ∫ y in (fun y : Y => δ • y) ⁻¹' D (δ • j), g y ∂ν := by
    intro E _ _ j δ g
    rw [setIntegral_smul_of_measurePreserving ν hν δ⁻¹ (D (δ • j)) g]
    simp only [inv_inv]

  let e : I × Γ ≃ I × Γ :=
    { toFun := fun p => (p.2 • p.1, p.2⁻¹)
      invFun := fun p => (p.2 • p.1, p.2⁻¹)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have he : ∀ p : I × Γ, e p = (p.2 • p.1, p.2⁻¹) := fun p => rfl
  obtain ⟨c, hc⟩ : ∃ c : I × Γ → ℂ,
      ∀ p, c p = ∫ y in D p.1, f (p.2 • p.1) (p.2 • y) ∂ν := ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : I × Γ → ℝ,
      ∀ p, a p = ∫ y in D p.1, ‖f (p.2 • p.1) (p.2 • y)‖ ∂ν := ⟨_, fun _ => rfl⟩
  have hce : ∀ p : I × Γ,
      c (e p) = ∫ y in (fun y : Y => p.2 • y) ⁻¹' D (p.2 • p.1), f p.1 y ∂ν := by
    rintro ⟨j, δ⟩
    rw [he, hc]
    dsimp only
    simp only [inv_smul_smul]
    exact hmove j δ (f j)
  have hae : ∀ p : I × Γ,
      a (e p) = ∫ y in (fun y : Y => p.2 • y) ⁻¹' D (p.2 • p.1), ‖f p.1 y‖ ∂ν := by
    rintro ⟨j, δ⟩
    rw [he, ha]
    dsimp only
    simp only [inv_smul_smul]
    exact hmove j δ (fun y => ‖f j y‖)
  have hnorm_int : ∀ j, Integrable (fun y => ‖f j y‖) ν := fun j => (hf j).norm

  have ha0 : 0 ≤ a := fun p => by
    rw [Pi.zero_apply, ha]
    exact integral_nonneg fun _ => norm_nonneg _
  have hb_sum : Summable (a ∘ e) := by
    have h0 : 0 ≤ a ∘ e := fun p => ha0 (e p)
    refine (summable_prod_of_nonneg h0).2 ⟨fun j => ?_, ?_⟩
    · simp only [Function.comp_apply, hae]
      exact (hP j _ (hnorm_int j)).summable
    · simp only [Function.comp_apply, hae]
      have h1 : ∀ j : I, ∑' δ : Γ, ∫ y in (fun y : Y => δ • y) ⁻¹' D (δ • j), ‖f j y‖ ∂ν =
          ∫ y, ‖f j y‖ ∂ν := fun j => (hP j _ (hnorm_int j)).tsum_eq
      simpa only [h1] using hs
  have ha_sum : Summable a := e.summable_iff.1 hb_sum
  have hc_sum : Summable c := ha_sum.of_norm_bounded fun p => by
    rw [hc, ha]
    exact norm_integral_le_integral_norm _

  have hFint : ∀ (i : I) (γ : Γ), Integrable (fun y => f (γ • i) (γ • y)) (ν.restrict (D i)) :=
    fun i γ => ((hν γ).integrable_comp_of_integrable (hf (γ • i))).restrict
  have hFsum : ∀ i, Summable fun γ : Γ => ∫ y in D i, ‖f (γ • i) (γ • y)‖ ∂ν := fun i => by
    simpa only [ha] using ha_sum.prod_factor i
  have hmain := fun i => integrable_tsum_of_summable_integral_norm (ν.restrict (D i))
    (fun (γ : Γ) (y : Y) => f (γ • i) (γ • y)) (hFint i) (hFsum i)
  refine ⟨fun i => (hmain i).1, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun y => norm_nonneg _)
      (fun i => (hmain i).2) ?_
    simpa only [ha] using ((summable_prod_of_nonneg ha0).1 ha_sum).2
  · have hrow : ∀ i, ∫ y in D i, ∑' γ : Γ, f (γ • i) (γ • y) ∂ν = ∑' γ : Γ, c (i, γ) :=
      fun i => (integral_tsum_of_summable_integral_norm (hFint i) (hFsum i)).symm.trans
        (tsum_congr fun γ => (hc (i, γ)).symm)
    have hd : Summable fun p : I × Γ =>
        ∫ y in (fun y : Y => p.2 • y) ⁻¹' D (p.2 • p.1), f p.1 y ∂ν := by
      have h1 := e.summable_iff.2 hc_sum
      simpa only [Function.comp_def, hce] using h1
    calc ∑' i, ∫ y in D i, ∑' γ : Γ, f (γ • i) (γ • y) ∂ν = ∑' i, ∑' γ : Γ, c (i, γ) :=
          tsum_congr hrow
      _ = ∑' p, c p := (hc_sum.tsum_prod' hc_sum.prod_factor).symm
      _ = ∑' p, c (e p) := (e.tsum_eq c).symm
      _ = ∑' p : I × Γ, ∫ y in (fun y : Y => p.2 • y) ⁻¹' D (p.2 • p.1), f p.1 y ∂ν :=
          tsum_congr hce
      _ = ∑' j, ∑' δ : Γ, ∫ y in (fun y : Y => δ • y) ⁻¹' D (δ • j), f j y ∂ν :=
          hd.tsum_prod' hd.prod_factor
      _ = ∑' j, ∫ y, f j y ∂ν := tsum_congr fun j => (hP j (f j) (hf j)).tsum_eq
end GlobalTheory.SW
