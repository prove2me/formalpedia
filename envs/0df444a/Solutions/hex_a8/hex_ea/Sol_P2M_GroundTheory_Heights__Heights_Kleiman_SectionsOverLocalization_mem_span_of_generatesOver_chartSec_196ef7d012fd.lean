-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_generatesOver_chartSec_196ef7d012fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:14:23.38375+00:00
-- url     : https://prove2.me/submissions/6afc211a-4809-4420-981c-0fea31fded0e

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
import Theorems.hex_35.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_span_of_locIn_4db88a489a40
import Theorems.hex_ff.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_maximal_mul_mem_d91c6774f61c
import Theorems.hex_55.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_div_xProd_mem_f76b26a8f733
import Theorems.hex_3b.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_powMulMem_xProd_cd52fa98cae5
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_d8.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFDegree_equiv_3b6592683a09
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_6a.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_genInv_add_baseDeg_59eeac072240
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_03.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_powMulMem_d6aee0d3a73b
import Theorems.hex_29.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_iff_charts_20f006d7ccd3
import Theorems.hex_d7.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_Generated_equiv_67711faab90f
import Theorems.hex_6e.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_GradedMod_equiv_bab59235570c
import Theorems.hex_e4.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_IsGradedHom_equiv_a15063e9bd3b
import Theorems.hex_f3.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_PrimeFiltration_equiv_055a468f012b
import Theorems.hex_13.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_bundleA_equiv_9a6f65d8882f
import Theorems.hex_41.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_chartRingI_equiv_6c221ab935ac
import Theorems.hex_91.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_chartRing_equiv_3295007ad279
import Theorems.hex_16.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_dimCl_equiv_c39cbd206b03
import Theorems.hex_07.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lineX_equiv_6acfbe997019
import Theorems.hex_c3.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lmul_equiv_a9ac80d74948
import Theorems.hex_aa.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lpow_equiv_da141a3f94b8
import Theorems.hex_70.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_polyGraded_equiv_07714b7c3c16
import Theorems.hex_a7.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_secs_equiv_51d02eb19002
import Theorems.hex_6f.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_twist_equiv_61178bbb85a9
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω]
  {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀) (β : K → ℤ) {n : ℕ}
    (η : Fin n → Ω) (hgen : GeneratesOver S y β η) (I : Kleiman.Chart (baseVec y k₀ e)) (t : Ω)
    (ht : t ∈ chartSecOver S y k₀ e β I) :
    t ∈ Submodule.span (Kleiman.chartRing S (baseVec y k₀ e) I) (Set.range η) := by
  obtain ⟨m, hm⟩ := ht
  obtain ⟨i, hi⟩ := I.2.1
  have hxi : baseVec y k₀ e i ≠ 0 := (Kleiman.mem_support (baseVec y k₀ e)).mp (I.2.2 hi)
  have hxI : Kleiman.xProd I ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => (Kleiman.mem_support (baseVec y k₀ e)).mp (I.2.2 hj)
  have hA := chartRingOver_oneBlock_base (S := S) (y := y) (e := e) i
  have hAB : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => e.symm i) ≤
      Kleiman.chartRing S (baseVec y k₀ e) I := by
    rw [hA, TranslateEq.chartRing.equiv S (baseVec y k₀ e) hxi]
    exact Kleiman.chartRing_mono (Finset.singleton_subset_iff.mpr hi)
  have he : Kleiman.xProd I / baseVec y k₀ e i ^ I.1.card ∈
      chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => e.symm i) := by
    rw [hA]; exact xProd_div_pow_mem I i
  have hB : Kleiman.chartRing S (baseVec y k₀ e) I ≤ powMulMem _ _ he := by
    intro r hr
    obtain ⟨M, hM⟩ := chartRing_le_powMulMem_xProd (S := S) I hi hr
    exact ⟨M, by rw [hA]; exact hM⟩
  apply mem_of_forall_maximal_mul_mem
  intro P hP
  have hPp : P.IsPrime := hP.isPrime
  have heP : (⟨_, hAB he⟩ : Kleiman.chartRing S (baseVec y k₀ e) I) ∉ P := by
    intro h
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have hinv := pow_div_xProd_mem (S := S) I i
    have h1 : (1 : Kleiman.chartRing S (baseVec y k₀ e) I) = ⟨_, hinv⟩ * ⟨_, hAB he⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, OneMemClass.coe_one]
      field_simp
    rw [h1]
    exact P.mul_mem_left _ h
  have hloc := locIn_eq_of_le_powMulMem hAB he hB P hPp heP
  obtain ⟨d, hd, q, hq, hz⟩ := model_pt_of_prime (e := e) hy hxi (P.comap (Subalgebra.inclusion hAB))
    (Ideal.comap_isPrime _ _)
  have := hq
  have hzeq : IndefiniteRowSideFullHecke.Kleiman2.locIn (Kleiman.chartRing S (baseVec y k₀ e) I) P =
      IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y d) q := hloc.trans hz
  obtain ⟨u, hu, hsum⟩ := hgen d hd
  have hv : y ⟨k₀, d k₀⟩ ≠ 0 := hd k₀

  have hsec := (mem_secOver_iff_charts y _ _).mp hm d hd
  change Kleiman.xProd I ^ m * t * genInv y (β + ((m * I.1.card : ℕ) : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) d ∈ _
    at hsec
  rw [genInv_add_baseDeg β _ hd] at hsec
  have hvI : y ⟨k₀, d k₀⟩ ^ I.1.card / Kleiman.xProd I ∈ Kleiman.chartRing S (baseVec y k₀ e) I := by
    have := pow_div_xProd_mem (S := S) I (e (d k₀))
    simpa [baseVec_apply, IndefiniteRowSideFullHecke.Kleiman2.blockVec] using this
  have htw : t * genInv y β d ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y d) q := by
    have key : t * genInv y β d = Kleiman.xProd I ^ m * t *
        (genInv y β d * y ⟨k₀, d k₀⟩ ^ (-((m * I.1.card : ℕ) : ℤ))) *
        (y ⟨k₀, d k₀⟩ ^ I.1.card / Kleiman.xProd I) ^ m := by
      rw [zpow_neg, zpow_natCast, div_pow, ← pow_mul, mul_comm I.1.card m]
      field_simp
    rw [key]
    refine mul_mem (subset_locIn _ q hsec) ?_
    rw [← hzeq]
    exact pow_mem (subset_locIn _ P hvI) m
  have hζ : ∀ j, t * genInv y β d * u j ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn (Kleiman.chartRing S (baseVec y k₀ e) I) P := by
    intro j
    rw [hzeq]
    exact mul_mem htw (subset_locIn _ q (hu j))
  obtain ⟨b, hb, hbt⟩ := exists_mul_mem_span_of_locIn _ P _ η hζ
  refine ⟨b, hb, ?_⟩
  have key : ∑ j, t * genInv y β d * u j * η j = t := by
    calc ∑ j, t * genInv y β d * u j * η j = t * ∑ j, u j * (η j * genInv y β d) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = t := by rw [show genInv y β d = ∏ k, y ⟨k, d k⟩ ^ (-β k) from rfl, hsum, mul_one]
  rwa [key] at hbt
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
