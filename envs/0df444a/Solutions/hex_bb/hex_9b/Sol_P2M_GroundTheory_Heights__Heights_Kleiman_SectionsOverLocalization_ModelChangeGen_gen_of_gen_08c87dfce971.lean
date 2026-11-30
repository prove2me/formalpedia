-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_gen_of_gen_08c87dfce971
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:56:08.677131+00:00
-- url     : https://prove2.me/submissions/b0eeae44-8f6c-40d6-b063-399121bf528a

import Mathlib
import Definitions.hex_38.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneMemSecOverZero
import Definitions.hex_dd.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraMore
import Definitions.hex_5f.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockComp
import Definitions.hex_8d.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartOfMemSecOver
import Theorems.hex_82.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_mem_locIn_1fb89ba25aa0
import Theorems.hex_bb.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_inv_mem_locIn_c1ca0a45889e
import Theorems.hex_00.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_inv_not_mem_locIn_8581d87277d2
import Theorems.hex_22.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_mem_chart_of_mem_secOver_cdbdd66f2002
import Theorems.hex_4d.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_prod_twist_25f04a9f2868
import Theorems.hex_3c.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_exists_not_mem_e8e81515d32d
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelChangeGen
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelChangeGen
theorem _root_.solution {N : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
    {y : (Σ k, ι k) → Ω} {k₀ : K} {e : ι k₀ ≃ Fin (N + 1)}
    {K' : Type} [Fintype K'] [DecidableEq K'] {ι' : K' → Type}
    {y' : (Σ k, ι' k) → Ω} {k₀' : K'} {e' : ι' k₀' ≃ Fin (N + 1)}
    (hpts : IndefiniteRowSideFullHecke.Kleiman2.modelPts F y' ⊆ IndefiniteRowSideFullHecke.Kleiman2.modelPts F y)
    (hx : IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm = IndefiniteRowSideFullHecke.Kleiman2.blockVec y' k₀' ∘ e'.symm)
    {β : K → ℤ} {β' : K' → ℤ} (m : ℕ)
    (hs : secOver F y' (β' + (m : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀') ≤
      secOver F y (β + (m : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀))
    (hgen' : IndefiniteRowSideFullHecke.Kleiman2.IsGenerated F y' (β' + (m : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀'))
    {n : ℕ} {h : Fin n → Ω} (hh : ∀ j, h j ∈ secOver F y β) (hh' : ∀ j, h j ∈ secOver F y' β')
    (hg : GeneratesOver F y β h) : GeneratesOver F y' β' h := by
  intro c' hc'
  set g' := ∏ k, y' ⟨k, c' k⟩ ^ (-β' k) with hg'def
  have ht : ∀ j, h j * g' ∈ chartRingOver F y' c' := fun j => mem_chart_of_mem_secOver (hh' j) c' hc'
  let t : Fin n → chartRingOver F y' c' := fun j => ⟨h j * g', ht j⟩
  by_cases htop : Ideal.span (Set.range t) = ⊤
  · obtain ⟨u, hu⟩ := (Ideal.mem_span_range_iff_exists_fun).mp ((Ideal.eq_top_iff_one _).mp htop)
    refine ⟨fun j => u j, fun j => (u j).2, ?_⟩
    have := congrArg Subtype.val hu
    simpa [t] using this
  exfalso
  obtain ⟨p', hp'max, hle⟩ := Ideal.exists_le_maximal _ htop
  have hp' : p'.IsPrime := hp'max.isPrime
  obtain ⟨c, hc, p, hp, hzeq⟩ := hpts ⟨c', hc', p', hp', rfl⟩

  obtain ⟨r, sv, hsv, hsgen⟩ := hgen'
  obtain ⟨v, hv, hvsum⟩ := hsgen c' hc'
  simp only [prod_twist y' c' hc' β' k₀' m] at hvsum
  have hsv' : ∀ l, sv l * (g' * (y' ⟨k₀', c' k₀'⟩ ^ m)⁻¹) ∈ chartRingOver F y' c' := fun l => by
    have := mem_chart_of_mem_secOver (hsv l) c' hc'
    rwa [prod_twist y' c' hc' β' k₀' m] at this
  obtain ⟨l, hl⟩ := exists_not_mem p' _ hsv' v hv hvsum

  set g := ∏ k, y ⟨k, c k⟩ ^ (-β k) with hgdef
  obtain ⟨u, hu, husum⟩ := hg c hc
  obtain ⟨j, hj⟩ := exists_not_mem p _ (fun j => mem_chart_of_mem_secOver (hh j) c hc) u hu husum
  have hw : sv l * (g * (y ⟨k₀, c k₀⟩ ^ m)⁻¹) ∈ chartRingOver F y c := by
    have := mem_chart_of_mem_secOver (hs (hsv l)) c hc
    rwa [prod_twist y c hc β k₀ m] at this

  have hxa : y ⟨k₀, c k₀⟩ = y' ⟨k₀', e'.symm (e (c k₀))⟩ := by
    have := congrFun hx (e (c k₀))
    simpa [IndefiniteRowSideFullHecke.Kleiman2.blockVec] using this
  have hratio : y ⟨k₀, c k₀⟩ / y' ⟨k₀', c' k₀'⟩ ∈ chartRingOver F y' c' := by
    rw [hxa]
    exact Algebra.subset_adjoin ⟨⟨k₀', e'.symm (e (c k₀))⟩, rfl⟩

  have hne : ∀ {A : Subalgebra F Ω} {q : Ideal A} (a : A), a ∉ q → (a : Ω) ≠ 0 := fun a ha h0 =>
    ha (by rw [show a = 0 from Subtype.ext h0]; exact Submodule.zero_mem _)
  have hjne := hne _ hj
  have hlne := hne _ hl
  have hg'ne : g' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc' k)
  have hgne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc k)
  have hxa0 : y ⟨k₀, c k₀⟩ ≠ 0 := hc k₀
  have hxb0 : y' ⟨k₀', c' k₀'⟩ ≠ 0 := hc' k₀'
  have hhj : h j ≠ 0 := fun h0 => hjne (by simp [h0])
  have hsl : sv l ≠ 0 := fun h0 => hlne (by simp [h0])

  have hmemp : t j ∈ p' := hle (Ideal.subset_span ⟨j, rfl⟩)
  have hkey : (h j * g')⁻¹ =
      (h j * g)⁻¹ * (sv l * (g * (y ⟨k₀, c k₀⟩ ^ m)⁻¹)) *
        (sv l * (g' * (y' ⟨k₀', c' k₀'⟩ ^ m)⁻¹))⁻¹ * (y ⟨k₀, c k₀⟩ / y' ⟨k₀', c' k₀'⟩) ^ m := by
    rw [div_pow]
    field_simp
  apply inv_not_mem_locIn _ p' (t j) hmemp (mul_ne_zero hhj hg'ne)
  change (h j * g')⁻¹ ∈ _
  rw [hkey]
  refine mul_mem (mul_mem (mul_mem ?_ ?_) ?_) (pow_mem ?_ m)
  · rw [hzeq]; exact inv_mem_locIn _ p _ hj
  · rw [hzeq]; exact mem_locIn _ p ⟨_, hw⟩
  · exact inv_mem_locIn _ p' _ hl
  · exact mem_locIn _ p' ⟨_, hratio⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelChangeGen
