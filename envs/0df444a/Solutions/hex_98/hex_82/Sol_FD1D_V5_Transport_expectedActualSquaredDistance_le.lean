-- Prove2me | solution 1 for FD1D.V5.Transport.expectedActualSquaredDistance_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:26:03.876615+00:00
-- url     : https://prove2.me/submissions/d1ce51b2-d378-46bf-9356-c03abf90291b

import Definitions.hex_66.hex_7b.Def_FD1D_V5_QuantileSquared
import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Theorems.hex_fd.hex_30.Thm_FD1D_BellmanCertificate_DPoly_coeffs_ofNat
import Theorems.hex_90.hex_ce.Thm_FD1D_BellmanCertificate_DPoly_coeffs_one
import Theorems.hex_57.hex_82.Thm_FD1D_BellmanCertificate_DPoly_coeffs_zero
import Theorems.hex_cd.hex_d6.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_cons
import Theorems.hex_85.hex_dd.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_nil
import Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
import Theorems.hex_db.hex_57.Thm_FD1D_BellmanCertificate_DPoly_eval_zero
import Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
import Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
import Theorems.hex_bc.hex_fa.Thm_FD1D_BellmanCertificate_eval1_neg
import Theorems.hex_ae.hex_e1.Thm_FD1D_BellmanCertificate_eval1_one
import Theorems.hex_ef.hex_34.Thm_FD1D_BellmanCertificate_eval1_pow
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
import Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
import Theorems.hex_8e.hex_32.Thm_FD1D_BellmanCertificate_eval2_neg
import Theorems.hex_03.hex_3b.Thm_FD1D_BellmanCertificate_eval2_one
import Theorems.hex_83.hex_ef.Thm_FD1D_BellmanCertificate_eval2_pow
import Theorems.hex_0b.hex_88.Thm_FD1D_BellmanCertificate_eval2_zero
import Theorems.hex_7b.hex_a3.Thm_FD1D_BellmanCertificate_eval3_U
import Theorems.hex_a4.hex_e7.Thm_FD1D_BellmanCertificate_eval3_V
import Theorems.hex_ff.hex_53.Thm_FD1D_BellmanCertificate_eval3_Z
import Theorems.hex_86.hex_55.Thm_FD1D_BellmanCertificate_eval3_add
import Theorems.hex_34.hex_4a.Thm_FD1D_BellmanCertificate_eval3_fifty
import Theorems.hex_c5.hex_90.Thm_FD1D_BellmanCertificate_eval3_four
import Theorems.hex_e4.hex_ab.Thm_FD1D_BellmanCertificate_eval3_mul
import Theorems.hex_2e.hex_01.Thm_FD1D_BellmanCertificate_eval3_neg
import Theorems.hex_27.hex_74.Thm_FD1D_BellmanCertificate_eval3_one
import Theorems.hex_2b.hex_45.Thm_FD1D_BellmanCertificate_eval3_pow
import Theorems.hex_d5.hex_66.Thm_FD1D_BellmanCertificate_eval3_seven
import Theorems.hex_c7.hex_08.Thm_FD1D_BellmanCertificate_eval3_sixHundred
import Theorems.hex_d4.hex_a7.Thm_FD1D_BellmanCertificate_eval3_sub
import Theorems.hex_7e.hex_76.Thm_FD1D_BellmanCertificate_eval3_three
import Theorems.hex_1b.hex_a1.Thm_FD1D_BellmanCertificate_eval3_twelve
import Theorems.hex_16.hex_4e.Thm_FD1D_BellmanCertificate_eval3_twentyFive
import Theorems.hex_bf.hex_d6.Thm_FD1D_BellmanCertificate_eval3_two
import Theorems.hex_99.hex_fb.Thm_FD1D_BellmanCertificate_eval3_zero
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_37.hex_2c.Thm_FD1D_FiniteLaw_timeAverage_mass
import Theorems.hex_d9.hex_f4.Thm_FD1D_FiniteLaw_timeLiftPerm_apply
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
import Theorems.hex_d5.hex_40.Thm_FD1D_HierarchicalDynamics_inBlock_eq_false
import Theorems.hex_1f.hex_09.Thm_FD1D_HierarchicalDynamics_inBlock_eq_true
import Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
import Theorems.hex_27.hex_01.Thm_FD1D_HierarchicalDynamics_stateDyadicMassAt_leaf_probability
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_fd.hex_a8.Thm_FD1D_SupplyConfiguration_countState_apply
import Theorems.hex_ee.hex_26.Thm_FD1D_SupplyConfiguration_selectedSupplyPoint_measurable
import Theorems.hex_f1.hex_de.Thm_FD1D_SupplyConfiguration_selectedSupplyPoint_mem_unit
import Theorems.hex_86.hex_b2.Thm_FD1D_SupplyConfiguration_selectedSupplyPoint_sub_quantile_le_ae
import Theorems.hex_e4.hex_93.Thm_FD1D_TreeSymmetry_inventoryPerm_singleton
import Theorems.hex_13.hex_94.Thm_FD1D_TreeSymmetry_permuteLaw_mass
import Theorems.hex_16.hex_68.Thm_FD1D_TreeSymmetry_stateAggregate_eq_aggregatedInventory
import Theorems.hex_4d.hex_1f.Thm_FD1D_V5_Dynamics_deletionRule_prob
import Theorems.hex_ba.hex_cb.Thm_FD1D_V5_Dynamics_kernel_apply
import Theorems.hex_53.hex_25.Thm_FD1D_V5_Transport_stateDyadicMassAt_leaf_probability
import Theorems.hex_82.hex_59.Thm_FD1D_V5_TreePolicy_intervalMass_leftChild
import Theorems.hex_4f.hex_27.Thm_FD1D_V5_TreePolicy_intervalMass_rightChild
import Theorems.hex_7e.hex_84.Thm_FD1D_V5_TreePolicy_intervalMass_root
import Theorems.hex_02.hex_30.Thm_FD1D_V5_TreePolicy_rate_leftChild
import Theorems.hex_d7.hex_d3.Thm_FD1D_V5_TreePolicy_rate_rightChild
import Theorems.hex_94.hex_10.Thm_FD1D_V5_TreePolicy_rate_root
import Theorems.hex_dc.hex_fb.Thm_FD1D_assignmentCount_perm
import Theorems.hex_5f.hex_11.Thm_FD1D_cdfTransportArea_nonneg
import Theorems.hex_62.hex_40.Thm_FD1D_dyadicCellWidth_pos
import Theorems.hex_5b.hex_40.Thm_FD1D_harmonicPotential_zero
import Theorems.hex_31.hex_7c.Thm_FD1D_integral_abs_sq_le_integral_sq
import Theorems.hex_fe.hex_c7.Thm_FD1D_inventoryStatePerm_count
import Theorems.hex_a4.hex_87.Thm_FD1D_inventoryStatePerm_image_count
import Theorems.hex_29.hex_ca.Thm_FD1D_leafCount_eq_pow
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
import Theorems.hex_f3.hex_64.Thm_FD1D_refreshedLaw_mass
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_ofNat
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_one
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_const
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_add
attribute [local simp] FD1D.BellmanCertificate.eval1_mul
attribute [local simp] FD1D.BellmanCertificate.eval1_neg
attribute [local simp] FD1D.BellmanCertificate.eval1_one
attribute [local simp] FD1D.BellmanCertificate.eval1_pow
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval2_add
attribute [local simp] FD1D.BellmanCertificate.eval2_mul
attribute [local simp] FD1D.BellmanCertificate.eval2_neg
attribute [local simp] FD1D.BellmanCertificate.eval2_one
attribute [local simp] FD1D.BellmanCertificate.eval2_pow
attribute [local simp] FD1D.BellmanCertificate.eval2_zero
attribute [local simp] FD1D.BellmanCertificate.eval3_U
attribute [local simp] FD1D.BellmanCertificate.eval3_V
attribute [local simp] FD1D.BellmanCertificate.eval3_Z
attribute [local simp] FD1D.BellmanCertificate.eval3_add
attribute [local simp] FD1D.BellmanCertificate.eval3_fifty
attribute [local simp] FD1D.BellmanCertificate.eval3_four
attribute [local simp] FD1D.BellmanCertificate.eval3_mul
attribute [local simp] FD1D.BellmanCertificate.eval3_neg
attribute [local simp] FD1D.BellmanCertificate.eval3_one
attribute [local simp] FD1D.BellmanCertificate.eval3_pow
attribute [local simp] FD1D.BellmanCertificate.eval3_seven
attribute [local simp] FD1D.BellmanCertificate.eval3_sixHundred
attribute [local simp] FD1D.BellmanCertificate.eval3_sub
attribute [local simp] FD1D.BellmanCertificate.eval3_three
attribute [local simp] FD1D.BellmanCertificate.eval3_twelve
attribute [local simp] FD1D.BellmanCertificate.eval3_twentyFive
attribute [local simp] FD1D.BellmanCertificate.eval3_two
attribute [local simp] FD1D.BellmanCertificate.eval3_zero
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.FiniteLaw.timeAverage_mass
attribute [local simp] FD1D.FiniteLaw.timeLiftPerm_apply
attribute [local simp] FD1D.HierarchicalDynamics.deletionRule_prob
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_false
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_true
attribute [local simp] FD1D.HierarchicalDynamics.kernel_apply
attribute [local simp] FD1D.HierarchicalDynamics.stateDyadicMassAt_leaf_probability
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_root
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_root
attribute [local simp] FD1D.SupplyConfiguration.countState_apply
attribute [local simp] FD1D.TreeSymmetry.inventoryPerm_singleton
attribute [local simp] FD1D.TreeSymmetry.permuteLaw_mass
attribute [local simp] FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
attribute [local simp] FD1D.V5.Dynamics.deletionRule_prob
attribute [local simp] FD1D.V5.Dynamics.kernel_apply
attribute [local simp] FD1D.V5.Transport.stateDyadicMassAt_leaf_probability
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_leftChild
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_rightChild
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_root
attribute [local simp] FD1D.V5.TreePolicy.rate_leftChild
attribute [local simp] FD1D.V5.TreePolicy.rate_rightChild
attribute [local simp] FD1D.V5.TreePolicy.rate_root
attribute [local simp] FD1D.assignmentCount_perm
attribute [local simp] FD1D.harmonicPotential_zero
attribute [local simp] FD1D.inventoryStatePerm_count
attribute [local simp] FD1D.inventoryStatePerm_image_count
attribute [local simp] FD1D.leafCount_eq_pow
attribute [local simp] FD1D.natFloor_parameterRatio
attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.refreshedLaw_mass
attribute [local simp] FD1D.weightedLevel_zero


section
namespace FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
private theorem selectedSquaredDistance_integrable
    (C : SupplyConfiguration L m) (q : DyadicMass L)
    (fallback : Fin m) :
    IntegrableOn
      (fun u => (C.selectedSupplyPoint q fallback u - u) ^ 2)
      (Icc (0 : ℝ) 1) := by
  apply Measure.integrableOn_of_bounded (by simp [Real.volume_Icc])
    (((C.selectedSupplyPoint_measurable q fallback).sub
      measurable_id).pow_const 2).aestronglyMeasurable (M := 1)
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro u hu
  change ‖(C.selectedSupplyPoint q fallback u - u) ^ 2‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hs := C.selectedSupplyPoint_mem_unit q fallback u
  have habs :
      |C.selectedSupplyPoint q fallback u - u| ≤ 1 :=
    abs_le.2 ⟨by linarith [hs.1, hu.2], by linarith [hs.2, hu.1]⟩
  calc
    (C.selectedSupplyPoint q fallback u - u) ^ 2 =
        |C.selectedSupplyPoint q fallback u - u| ^ 2 := by
      rw [sq_abs]
    _ ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
private theorem quantileDisplacement_integrable
    (q : DyadicMass L) (hq : q.IsProbability) :
    IntegrableOn (fun u => q.quantile u - u) (Icc (0 : ℝ) 1) := by
  apply Measure.integrableOn_of_bounded (by simp [Real.volume_Icc])
    (q.quantile_measurable.sub measurable_id).aestronglyMeasurable (M := 1)
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro u hu
  change ‖q.quantile u - u‖ ≤ 1
  rw [Real.norm_eq_abs]
  have hqUnit := q.quantile_mem_unit hq.nonneg hu.1
    (by simpa [hq.total_eq_one] using hu.2)
  exact abs_le.2
    ⟨by linarith [hqUnit.1, hu.2], by linarith [hqUnit.2, hu.1]⟩
private theorem quantileSquaredDisplacement_integrable
    (q : DyadicMass L) (hq : q.IsProbability) :
    IntegrableOn (fun u => (q.quantile u - u) ^ 2)
      (Icc (0 : ℝ) 1) := by
  apply Measure.integrableOn_of_bounded (by simp [Real.volume_Icc])
    ((q.quantile_measurable.sub measurable_id).pow_const
      2).aestronglyMeasurable (M := 1)
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro u hu
  change ‖(q.quantile u - u) ^ 2‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hqUnit := q.quantile_mem_unit hq.nonneg hu.1
    (by simpa [hq.total_eq_one] using hu.2)
  have habs : |q.quantile u - u| ≤ 1 :=
    abs_le.2
      ⟨by linarith [hqUnit.1, hu.2],
        by linarith [hqUnit.2, hu.1]⟩
  calc
    (q.quantile u - u) ^ 2 = |q.quantile u - u| ^ 2 := by
      rw [sq_abs]
    _ ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
end
end FD1D.V5.Transport
end

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (C : SupplyConfiguration L m) (q : DyadicMass L)
    (hq : q.IsProbability) (hsupport : C.Supports q)
    (fallback : Fin m) :
    expectedActualSquaredDistance C q fallback ≤
      (dyadicCellWidth L +
        Real.sqrt
          (∫ u in Icc (0 : ℝ) 1, (q.quantile u - u) ^ 2)) ^ 2 := by
  let d : ℝ → ℝ := fun u => q.quantile u - u
  let w : ℝ := dyadicCellWidth L
  have hw : 0 ≤ w := (dyadicCellWidth_pos L).le
  have hselected :=
    selectedSquaredDistance_integrable C q fallback
  have hd : IntegrableOn d (Icc (0 : ℝ) 1) := by
    simpa [d] using quantileDisplacement_integrable q hq
  have hdabs : IntegrableOn (fun u => |d u|) (Icc (0 : ℝ) 1) :=
    hd.norm
  have hdsq : IntegrableOn (fun u => d u ^ 2) (Icc (0 : ℝ) 1) := by
    simpa [d] using quantileSquaredDisplacement_integrable q hq
  have hconst :
      IntegrableOn (fun _ : ℝ => w ^ 2) (Icc (0 : ℝ) 1) :=
    integrableOn_const (C := w ^ 2) (by simp [Real.volume_Icc])
  have hlinear :
      IntegrableOn (fun u => 2 * w * |d u|) (Icc (0 : ℝ) 1) :=
    hdabs.const_mul (2 * w)
  have hrhs :
      IntegrableOn
        (fun u => w ^ 2 + 2 * w * |d u| + d u ^ 2)
        (Icc (0 : ℝ) 1) :=
    (hconst.add hlinear).add hdsq
  have hclose := C.selectedSupplyPoint_sub_quantile_le_ae
    q hq hsupport fallback
  have hpoint :
      ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
        (C.selectedSupplyPoint q fallback u - u) ^ 2 ≤
          w ^ 2 + 2 * w * |d u| + d u ^ 2 := by
    have hclose' :
        ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
          |C.selectedSupplyPoint q fallback u - q.quantile u| ≤ w := by
      simpa [DyadicMass.uniformDemand, w] using hclose
    filter_upwards [hclose'] with u hu
    have htriangle :
        |C.selectedSupplyPoint q fallback u - u| ≤ w + |d u| := by
      calc
        |C.selectedSupplyPoint q fallback u - u| ≤
            |C.selectedSupplyPoint q fallback u - q.quantile u| +
              |q.quantile u - u| := abs_sub_le _ _ _
        _ ≤ w + |d u| := by
          have h := add_le_add_right hu |q.quantile u - u|
          simpa [d, add_comm] using h
    have hnonneg : 0 ≤ w + |d u| :=
      add_nonneg hw (abs_nonneg _)
    have hsquare :
        |C.selectedSupplyPoint q fallback u - u| ^ 2 ≤
          (w + |d u|) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) hnonneg).2 htriangle
    calc
      (C.selectedSupplyPoint q fallback u - u) ^ 2 =
          |C.selectedSupplyPoint q fallback u - u| ^ 2 := by
        rw [sq_abs]
      _ ≤ (w + |d u|) ^ 2 := hsquare
      _ = w ^ 2 + 2 * w * |d u| + d u ^ 2 := by
        rw [← sq_abs (d u)]
        ring
  have hintegral :
      expectedActualSquaredDistance C q fallback ≤
        w ^ 2 + 2 * w * cdfTransportArea d +
          ∫ u in Icc (0 : ℝ) 1, d u ^ 2 := by
    calc
      expectedActualSquaredDistance C q fallback ≤
          ∫ u in Icc (0 : ℝ) 1,
            (w ^ 2 + 2 * w * |d u| + d u ^ 2) :=
        integral_mono_ae hselected hrhs hpoint
      _ = (∫ u in Icc (0 : ℝ) 1,
            (w ^ 2 + 2 * w * |d u|)) +
          ∫ u in Icc (0 : ℝ) 1, d u ^ 2 :=
        MeasureTheory.integral_add (hconst.add hlinear) hdsq
      _ = ((∫ u in Icc (0 : ℝ) 1, w ^ 2) +
            ∫ u in Icc (0 : ℝ) 1, 2 * w * |d u|) +
          ∫ u in Icc (0 : ℝ) 1, d u ^ 2 := by
        rw [MeasureTheory.integral_add hconst hlinear]
      _ = w ^ 2 +
          2 * w * (∫ u in Icc (0 : ℝ) 1, |d u|) +
          ∫ u in Icc (0 : ℝ) 1, d u ^ 2 := by
        rw [MeasureTheory.integral_const_mul]
        simp [Real.volume_Icc]
      _ = _ := rfl
  let D : ℝ := ∫ u in Icc (0 : ℝ) 1, d u ^ 2
  have hD : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have harea : 0 ≤ cdfTransportArea d :=
    cdfTransportArea_nonneg d
  have hareaSq : cdfTransportArea d ^ 2 ≤ D := by
    simpa [D] using integral_abs_sq_le_integral_sq hd hdsq
  have hareaSqrt : cdfTransportArea d ≤ Real.sqrt D :=
    (Real.le_sqrt harea hD).2 hareaSq
  have hsqrtD := Real.sq_sqrt hD
  calc
    expectedActualSquaredDistance C q fallback ≤
        w ^ 2 + 2 * w * cdfTransportArea d + D := hintegral
    _ ≤ (w + Real.sqrt D) ^ 2 := by
      nlinarith
    _ = (dyadicCellWidth L +
          Real.sqrt
            (∫ u in Icc (0 : ℝ) 1, (q.quantile u - u) ^ 2)) ^ 2 := by
      rfl
end FD1D.V5.Transport
