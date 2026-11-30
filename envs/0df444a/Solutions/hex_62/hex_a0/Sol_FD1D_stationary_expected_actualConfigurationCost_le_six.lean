-- Prove2me | solution 1 for FD1D.stationary_expected_actualConfigurationCost_le_six
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:21:28.689043+00:00
-- url     : https://prove2.me/submissions/6c94bae3-9dfc-46ad-8b8a-6e0cc160e379

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
import Theorems.hex_2d.hex_fa.Thm_FD1D_FiniteLaw_toPMF_apply
import Theorems.hex_56.hex_b4.Thm_FD1D_FiniteLaw_toMeasure_apply_singleton
import Theorems.hex_e3.hex_8f.Thm_FD1D_FiniteLaw_toMeasure_real_singleton
import Theorems.hex_6a.hex_61.Thm_FD1D_FiniteLaw_integral_toMeasure_eq_expect
import Theorems.hex_92.hex_aa.Thm_FD1D_FiniteKernel_rowLaw_mass
import Theorems.hex_49.hex_d6.Thm_FD1D_FiniteKernel_toKernel_apply
import Theorems.hex_c1.hex_e5.Thm_FD1D_HierarchicalDynamics_integral_actualConfigurationCost_le_expect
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
import Theorems.hex_b6.hex_1c.Thm_FD1D_HaarSupportNested_trans
import Theorems.hex_95.hex_96.Thm_FD1D_HierarchicalDynamics_concrete_stationary_haar_crossTerm_symmetry
import Theorems.hex_12.hex_17.Thm_FD1D_HierarchicalDynamics_concrete_transport_equation_three
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
import Theorems.hex_d5.hex_40.Thm_FD1D_HierarchicalDynamics_inBlock_eq_false
import Theorems.hex_1f.hex_09.Thm_FD1D_HierarchicalDynamics_inBlock_eq_true
import Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
import Theorems.hex_9d.hex_7d.Thm_FD1D_HierarchicalDynamics_kernel_irreducible
import Theorems.hex_27.hex_01.Thm_FD1D_HierarchicalDynamics_stateDyadicMassAt_leaf_probability
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_7b.hex_17.Thm_FD1D_SupplyConfiguration_canonicalFallback_val
import Theorems.hex_fd.hex_a8.Thm_FD1D_SupplyConfiguration_countState_apply
import Theorems.hex_23.hex_db.Thm_FD1D_SupplyConfiguration_ofCountState_countState
import Theorems.hex_c1.hex_fa.Thm_FD1D_SupplyConfiguration_ofCountState_leafCount
import Theorems.hex_bb.hex_d5.Thm_FD1D_SupplyConfiguration_ofCountState_location
import Theorems.hex_e4.hex_93.Thm_FD1D_TreeSymmetry_inventoryPerm_singleton
import Theorems.hex_13.hex_94.Thm_FD1D_TreeSymmetry_permuteLaw_mass
import Theorems.hex_16.hex_68.Thm_FD1D_TreeSymmetry_stateAggregate_eq_aggregatedInventory
import Theorems.hex_dc.hex_fb.Thm_FD1D_assignmentCount_perm
import Theorems.hex_5b.hex_40.Thm_FD1D_harmonicPotential_zero
import Theorems.hex_fe.hex_c7.Thm_FD1D_inventoryStatePerm_count
import Theorems.hex_a4.hex_87.Thm_FD1D_inventoryStatePerm_image_count
import Theorems.hex_29.hex_ca.Thm_FD1D_leafCount_eq_pow
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_98.hex_a3.Thm_FD1D_parameterA_cast_pos
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
import Theorems.hex_f3.hex_64.Thm_FD1D_refreshedLaw_mass
import Theorems.hex_8d.hex_84.Thm_FD1D_stationary_expected_cost_le_six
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
attribute [local simp] FD1D.SupplyConfiguration.canonicalFallback_val
attribute [local simp] FD1D.SupplyConfiguration.countState_apply
attribute [local simp] FD1D.SupplyConfiguration.ofCountState_countState
attribute [local simp] FD1D.SupplyConfiguration.ofCountState_leafCount
attribute [local simp] FD1D.SupplyConfiguration.ofCountState_location
attribute [local simp] FD1D.TreeSymmetry.inventoryPerm_singleton
attribute [local simp] FD1D.TreeSymmetry.permuteLaw_mass
attribute [local simp] FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
attribute [local simp] FD1D.assignmentCount_perm
attribute [local simp] FD1D.harmonicPotential_zero
attribute [local simp] FD1D.inventoryStatePerm_count
attribute [local simp] FD1D.inventoryStatePerm_image_count
attribute [local simp] FD1D.leafCount_eq_pow
attribute [local simp] FD1D.natFloor_parameterRatio
attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.refreshedLaw_mass
attribute [local simp] FD1D.weightedLevel_zero


attribute [local simp] FD1D.FiniteLaw.toPMF_apply
attribute [local simp] FD1D.FiniteLaw.toMeasure_apply_singleton
attribute [local simp] FD1D.FiniteLaw.toMeasure_real_singleton
attribute [local simp] FD1D.FiniteLaw.integral_toMeasure_eq_expect
attribute [local simp] FD1D.FiniteKernel.rowLaw_mass
attribute [local simp] FD1D.FiniteKernel.toKernel_apply

set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
namespace FD1D
theorem _root_.solution
    {m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace
      (InventoryState (DyadicNode (treeDepth m)) m)]
    [MeasurableSingletonClass
      (InventoryState (DyadicNode (treeDepth m)) m)]
    (P : Measure Ω)
    (μ : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m))
    (C : Ω → SupplyConfiguration (treeDepth m) m)
    (hstate : AEMeasurable (fun ω => (C ω).countState) P)
    (hcost : Integrable (fun ω =>
      HierarchicalDynamics.actualConfigurationCost
        (parameterA m : ℝ) (by omega) (C ω)) P)
    (hmap :
      Measure.map (fun ω => (C ω).countState) P = μ.toMeasure)
    (hμ : (parameterizedKernel m hm).IsStationary μ) :
    ∫ ω,
        HierarchicalDynamics.actualConfigurationCost
          (parameterA m : ℝ) (by omega) (C ω) ∂P ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  have ha := parameterA_cast_pos hm
  have hmpos : 0 < m := by omega
  let bound :
      InventoryState (DyadicNode (treeDepth m)) m → ℝ := fun x =>
    1 / ((2 ^ treeDepth m : ℕ) : ℝ) +
      cdfTransportArea
        (haarCombination (haarNodeLeft (L := treeDepth m))
          (haarNodeWidth (L := treeDepth m))
          (HierarchicalDynamics.stateHaarCoefficient
            (parameterA m : ℝ) x))
  have hspatial :
      ∫ ω,
          HierarchicalDynamics.actualConfigurationCost
            (parameterA m : ℝ) hmpos (C ω) ∂P ≤
        μ.expect bound := by
    simpa [bound] using
      (HierarchicalDynamics.integral_actualConfigurationCost_le_expect
        (L := treeDepth m) (m := m)
        (parameterA m : ℝ) ha hmpos P μ C hstate hcost hmap)
  have hμ' :
      (HierarchicalDynamics.kernel
        (L := treeDepth m) (m := m)
        (parameterA m : ℝ) ha hmpos).IsStationary μ := by
    simpa [parameterizedKernel] using hμ
  have hHazard :
      parameterizedHazardEnergy m =
        fun x => HierarchicalDynamics.stateHazardEnergy
          (parameterA m : ℝ) x (treeDepth m) := rfl
  have htransport :
      μ.expect bound ≤
        1 / (leafCount m : ℝ) +
          (parameterA m : ℝ) / Real.sqrt 6 *
            Real.sqrt
              (μ.expect (parameterizedHazardEnergy m) -
                1 / (m : ℝ) ^ 2) := by
    rw [hHazard]
    simpa [bound, leafCount] using
      (HierarchicalDynamics.concrete_transport_equation_three
        μ (fun x => x) bound (parameterA m : ℝ) ha hmpos
        (fun _ => le_rfl)
        (by
          simpa using
            HierarchicalDynamics.concrete_stationary_haar_crossTerm_symmetry
              (parameterA m : ℝ) ha hmpos μ
              (HierarchicalDynamics.kernel_irreducible
                (parameterA m : ℝ) ha hmpos) hμ'))
  exact hspatial.trans
    (stationary_expected_cost_le_six hm μ bound hμ htransport)
end FD1D
