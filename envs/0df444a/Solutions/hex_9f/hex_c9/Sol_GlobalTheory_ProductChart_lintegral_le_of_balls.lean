-- Prove2me | solution 1 for GlobalTheory.ProductChart.lintegral_le_of_balls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:28:36.590155+00:00
-- url     : https://prove2.me/submissions/afe1d877-4bfb-404e-8333-20780a24b814

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
open Metric Set Filter Topology
open scoped ENNReal
namespace GlobalTheory.ProductChart
theorem _root_.solution {N : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (Θ : EuclideanSpace ℝ (Fin N) → Y) (U : Set (EuclideanSpace ℝ (Fin N))) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hU : IsOpen U) (hΘ : Continuous Θ) (hinj : InjOn Θ U)
    (hb : ∀ t ∈ U, ∀ a : ℝ≥0∞, a < 1 →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), a * volume (closedBall t r) ≤ K * μ (Θ '' closedBall t r))
    (Φ : Y → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ t in U, Φ (Θ t) ≤ K * ∫⁻ y in Θ '' U, Φ y ∂μ := by
  have he : MeasurableEmbedding (U.domRestrict Θ) :=
    ContinuousOn.measurableEmbedding hU.measurableSet hΘ.continuousOn hinj
  set ν : Measure (EuclideanSpace ℝ (Fin N)) := (μ.comap (U.domRestrict Θ)).map Subtype.val with hν
  have hνa : ∀ A, MeasurableSet A → ν A = μ (Θ '' (A ∩ U)) := by
    intro A hA
    rw [hν, Measure.map_apply measurable_subtype_coe hA, he.comap_apply]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff, Set.domRestrict_apply]
    constructor
    · rintro ⟨a, ha, hA, rfl⟩; exact ⟨a, ⟨hA, ha⟩, rfl⟩
    · rintro ⟨a, ⟨hA, ha⟩, rfl⟩; exact ⟨a, ha, hA, rfl⟩
  haveI : IsFiniteMeasureOnCompacts (K • ν) := ⟨fun A hA => by
    rw [Measure.smul_apply, smul_eq_mul, hνa A hA.measurableSet]
    refine ENNReal.mul_lt_top hK.lt_top ?_
    exact (measure_mono (image_mono Set.inter_subset_left)).trans_lt (hA.image hΘ).measure_lt_top⟩
  haveI : IsLocallyFiniteMeasure (K • ν) := inferInstance
  have hle : volume.restrict U ≤ K • ν := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.restrict_apply hA]
    refine le_trans ?_ (measure_mono (μ := K • ν) (Set.inter_subset_left (t := U)))
    refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
    have := (Besicovitch.vitaliFamily (volume : Measure (EuclideanSpace ℝ (Fin N)))).measure_le_of_frequently_le
      (ρ := a • volume) (K • ν) Measure.smul_absolutelyContinuous (A ∩ U) ?_
    · simpa using this
    intro x hx
    refine (Besicovitch.tendsto_filterAt volume x).frequently ?_
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ U :=
      (eventually_closedBall_subset (hU.mem_nhds hx.2)).filter_mono nhdsWithin_le_nhds
    refine ((hb x hx.2 a ha).and h1).frequently.mono fun r hr => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      hνa _ measurableSet_closedBall, Set.inter_eq_left.2 hr.2]
    exact hr.1
  calc ∫⁻ t in U, Φ (Θ t) ≤ ∫⁻ t, Φ (Θ t) ∂(K • ν) := lintegral_mono' hle le_rfl
    _ = K * ∫⁻ t, Φ (Θ t) ∂ν := by rw [lintegral_smul_measure, smul_eq_mul]
    _ = K * ∫⁻ y in Θ '' U, Φ y ∂μ := by
      congr 1
      rw [hν, lintegral_map (f := fun t => Φ (Θ t)) (hΦ.comp hΘ.measurable) measurable_subtype_coe,
        ← Set.range_domRestrict, ← he.map_comap, he.lintegral_map]
      rfl
end GlobalTheory.ProductChart
