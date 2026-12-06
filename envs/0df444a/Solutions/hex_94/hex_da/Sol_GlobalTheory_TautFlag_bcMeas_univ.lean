-- Prove2me | solution 1 for GlobalTheory.TautFlag.bcMeas_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:33:17.22663+00:00
-- url     : https://prove2.me/submissions/003c503c-b505-4c4a-a563-2c06acc1337c

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Definitions.hex_d2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstIsometricDualO1Statement
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1Statement
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValueStatement
import Definitions.hex_fc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
import Theorems.hex_dd.hex_d2.Thm_GlobalTheory_TautFlag_exists_chart
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_8f.hex_b6.Thm_GlobalTheory_ArithHeightModel_integral_dens
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_42.hex_36.Thm_GlobalTheory_CxPts_mem_ptsIn_basicOpen
import Theorems.hex_32.hex_87.Thm_GlobalTheory_CxPts_secondCountableTopology_of_isProjOver
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ca.hex_1b.Thm_GlobalTheory_Met_bcDens_eq
import Theorems.hex_11.hex_97.Thm_GlobalTheory_Met_bcMeas_apply
import Theorems.hex_3e.hex_3f.Thm_GlobalTheory_ProjSpace_isProjOver_pspace_str
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_T_hermitian_matrix_green_value
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_90.hex_8c.Thm_GlobalTheory_WeierstrassCurve_basicOpen_ratioOn
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_bb.hex_37.Thm_P2M_GlobalTheory_TautFlag_gram_adapt__190c8dcab31b
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.ProjSpace GlobalTheory.HermFrame GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TautFlag
namespace GlobalTheory.TautFlag
theorem _root_.solution (σ : ℤ →+* ℂ) : ((stdH.h.stepMet flag 1).met σ).bcMeas (r := 1) (s := 1)
    (VMetric.stepSeq_shortExact flag 1) (flag.isVB (Fin.castSucc 1)) (flag.isVB_gr 1) Set.univ = 1 := by
  have := CxPts.secondCountableTopology_of_isProjOver σ (isProjOver_pspace_str ℤ 1)
  have H : ((stdH.h.stepMet flag 1).met σ).IsCInf := (stdH.cInf.restrict _ _) σ
  obtain ⟨c, hs, ht, hx⟩ := exists_chart σ 0
  obtain ⟨c', hs', -, hx'⟩ := exists_chart σ 1
  have hm : MeasurableSet c.e.source := c.e.open_source.measurableSet
  have hc (y : CxPts (PSpace.str ℤ 1) σ) (hy : y ∈ c.e.sourceᶜ) : y ∈ c'.e.source := by
    obtain ⟨j, hj⟩ := exists_mem_chart ℤ 1 (y.1 (IsLocalRing.closedPoint ℂ))
    rw [hs']
    rw [hs] at hy
    fin_cases j
    · exact absurd (mem_ptsIn.2 hj) hy
    · exact mem_ptsIn.2 hj
  have h₀ : ((stdH.h.stepMet flag 1).met σ).bcMeas (r := 1) (s := 1) (VMetric.stepSeq_shortExact flag 1)
      (flag.isVB (Fin.castSucc 1)) (flag.isVB_gr 1) c.e.sourceᶜ = 0 := by
    refine (Met.bcMeas_apply (r := 1) (s := 1) _ _ _ c' H hm.compl hc).trans
      (setLIntegral_measure_zero _ _ (measure_mono_null (t := {0}) ?_ (measure_singleton _)))
    rintro _ ⟨y, hy, rfl⟩
    have h₁ : c'.e y 0 = 0 := by
      rw [hx' y (hc y hy)]
      by_contra h
      have h₂ := (mem_ptsIn_basicOpen (hs' ▸ hc y hy) _).2 h
      rw [ratio, basicOpen_ratioOn] at h₂
      exact hy (hs ▸ (mem_ptsIn_inf.1 h₂).2)
    ext i
    rw [Subsingleton.elim i 0, h₁]
    rfl
  have hmem (v) : c.e.symm v ∈ c.e.source := c.e.map_target (ht ▸ trivial)
  have hr (v) : c.e (c.e.symm v) = v := c.e.right_inv (ht ▸ trivial)
  have hz (v) : ev _ σ (chart ℤ 1 0) (ratio ℤ 1 0 1) (c.e.symm v) = v 0 :=
    (hx _ (hmem v)).symm.trans (by rw [hr])
  have h1 (v) : ev _ σ (chart ℤ 1 0) (ratio ℤ 1 0 0) (c.e.symm v) = 1 := by
    rw [ev_eq (hs ▸ hmem v), ratio, ratioOn_self, map_one]
  have hG : (fun v => ((stdH.h.stepMet flag 1).met σ).gram (adapt₁ 0).frame (c.e.symm v)) =
      fun w : ReciprocityTheory.L2DbarEstimates.V 1 => (Matrix.fromBlocks (Matrix.of fun _ _ => 1 + w 0 * starRingEnd ℂ (w 0))
        (Matrix.of fun _ _ => w 0) (Matrix.of fun _ _ => starRingEnd ℂ (w 0)) 1 :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := funext fun v => by
    have e₁ : nsqV 0 (c.e.symm v) = 1 + v 0 * starRingEnd ℂ (v 0) := by
      rw [nsqV, h1, hz, map_one, mul_one]
    have e₂ : ipVT 0 (c.e.symm v) = v 0 := hz v
    rw [gram_adapt₁ 0 (hs ▸ hmem v), e₁, e₂]
  have hd (v) : ((stdH.h.stepMet flag 1).met σ).bcDens (r := 1) (s := 1) (VMetric.stepSeq_shortExact flag 1)
      (flag.isVB (Fin.castSucc 1)) (flag.isVB_gr 1) c (c.e.symm v) =
        1 / Real.pi * (ArithHeightModel.u v ^ 2)⁻¹ := by
    refine (Met.bcDens_eq (r := 1) (s := 1) _ _ _ (adapt₁ 0) c H (hmem v) (hs ▸ hmem v)).trans ?_
    refine Eq.trans ?_ (GlobalTheory.T.hermitian_matrix_green_value v)
    exact congrArg₂ (fun K w => 2 * diagVal (extTrace K w) (EuclideanSpace.single 0 1)) hG (hr v)
  have hn (v : ReciprocityTheory.L2DbarEstimates.V 1) : 0 ≤ 1 / Real.pi * (ArithHeightModel.u v ^ 2)⁻¹ := by
    have := Real.pi_pos; positivity
  rw [← measure_add_measure_compl hm, h₀, add_zero]
  refine (Met.bcMeas_apply (r := 1) (s := 1) _ _ _ c H hm subset_rfl).trans ?_
  rw [c.e.image_source_eq_target, ht, Measure.restrict_univ]
  refine (lintegral_congr fun v => congrArg ENNReal.ofReal (hd v)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero
    (ArithHeightModel.integral_dens.trans_ne one_ne_zero)) (.of_forall hn), ArithHeightModel.integral_dens,
    ENNReal.ofReal_one]
end GlobalTheory.TautFlag
