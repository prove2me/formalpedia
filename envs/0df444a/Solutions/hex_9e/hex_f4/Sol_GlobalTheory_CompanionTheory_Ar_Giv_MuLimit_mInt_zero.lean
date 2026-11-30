-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MuLimit.mInt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:40:30.013362+00:00
-- url     : https://prove2.me/submissions/2e08d05f-a7c7-42bf-9aee-8024993d592d

import Mathlib
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_99.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasureLimitStatementHolds
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
theorem _root_.solution [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Y : Set X) (Φ : Fin e → LocPot X)
    (G : X → ℝ) (hnull : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Yᶜ) = 0)
    (hd : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ Y → 0 ≤ locDens A Φ j y)
    (h1 : MIntegrable A Φ fun _ => 1) (h0 : mInt A Φ (fun _ => 1) = 0) : mInt A Φ G = 0 := by
  classical
  unfold mInt at h0 ⊢
  split_ifs at h0 ⊢ with hP
  swap
  · rfl
  set P := hP.some with hPdef
  unfold integralWith at h0 ⊢
  have hT : ∀ j, MeasurableSet (A.chart j).target := fun j => (A.chart j).open_target.measurableSet
  have hint : ∀ j, IntegrableOn (fun y => P.χ j ((A.chart j).symm y) * 1 * locDens A Φ j y)
      (A.chart j).target := by
    intro j
    have hcl : IsCompact (tsupport (P.χ j)) := (isClosed_tsupport _).isCompact
    have hKc : IsCompact ((A.chart j) '' tsupport (P.χ j)) :=
      hcl.image_of_continuousOn ((A.chart j).continuousOn.mono (P.tsupport_subset j))
    have hKs : (A.chart j) '' tsupport (P.χ j) ⊆ (A.chart j).target :=
      Set.image_subset_iff.2 fun x hx => (A.chart j).map_source (P.tsupport_subset j hx)
    have hc : ContinuousOn (fun y => P.χ j ((A.chart j).symm y)) ((A.chart j) '' tsupport (P.χ j)) := by
      have := (P.smooth j j).continuousOn
      refine this.mono fun y hy => ⟨hKs hy, Set.mem_univ _⟩
    have hK1 : IntegrableOn (fun y => P.χ j ((A.chart j).symm y) * (1 * locDens A Φ j y))
        ((A.chart j) '' tsupport (P.χ j)) :=
      (h1 j _ hKs hKc).continuousOn_mul hc hKc
    refine IntegrableOn.of_forall_diff_eq_zero (s := (A.chart j) '' tsupport (P.χ j)) ?_ (hT j) ?_
    · simpa only [mul_assoc] using hK1
    · rintro y ⟨hy, hyK⟩
      have : (A.chart j).symm y ∉ tsupport (P.χ j) := fun h =>
        hyK ⟨_, h, (A.chart j).right_inv hy⟩
      rw [image_eq_zero_of_notMem_tsupport this]
      ring
  have hnn : ∀ j, 0 ≤ᵐ[volume.restrict (A.chart j).target]
      fun y => P.χ j ((A.chart j).symm y) * 1 * locDens A Φ j y := by
    intro j
    have hae : ∀ᵐ y ∂(volume.restrict (A.chart j).target), (A.chart j).symm y ∈ Y := by
      rw [ae_restrict_iff' (hT j)]
      refine measure_mono_null (fun y hy => ?_) (hnull j)
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Classical.not_imp] at hy
      exact ⟨hy.1, hy.2⟩
    filter_upwards [hae, ae_restrict_mem (hT j)] with y hy hyT
    exact mul_nonneg (mul_nonneg (P.nonneg _ _) zero_le_one) (hd j y hyT hy)
  have hz : ∀ j ∈ Finset.univ, ∫ y in (A.chart j).target,
      P.χ j ((A.chart j).symm y) * 1 * locDens A Φ j y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => integral_nonneg_of_ae (hnn j)).1 h0
  refine Finset.sum_eq_zero fun j hj => ?_
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (hnn j) (hint j)).1 (hz j hj)
  have : (fun y => P.χ j ((A.chart j).symm y) * G ((A.chart j).symm y) * locDens A Φ j y)
      =ᵐ[volume.restrict (A.chart j).target] 0 := by
    filter_upwards [hzero] with y hy
    have hy' : P.χ j ((A.chart j).symm y) * 1 * locDens A Φ j y = 0 := hy
    show _ = (0 : ℝ)
    calc P.χ j ((A.chart j).symm y) * G ((A.chart j).symm y) * locDens A Φ j y
        = G ((A.chart j).symm y) * (P.χ j ((A.chart j).symm y) * 1 * locDens A Φ j y) := by ring
      _ = 0 := by rw [hy', mul_zero]
  rw [integral_congr_ae this]
  simp
end GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
