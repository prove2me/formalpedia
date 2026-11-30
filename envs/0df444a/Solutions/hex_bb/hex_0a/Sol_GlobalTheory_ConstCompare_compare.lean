-- Prove2me | solution 1 for GlobalTheory.ConstCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:01:56.458278+00:00
-- url     : https://prove2.me/submissions/b806a1b1-c675-4e96-9ad4-afd90be37f0e

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_d7.hex_85.Thm_GlobalTheory_ConstCompare_q_eq
import Theorems.hex_60.hex_68.Thm_GlobalTheory_ConstCompare_g0_eq
import Theorems.hex_c5.hex_dc.Thm_GlobalTheory_ConstCompare_c_eq
import Theorems.hex_8c.hex_28.Thm_GlobalTheory_ConstCompare_lamStar_eq
import Theorems.hex_2c.hex_dd.Thm_GlobalTheory_ConstCompare_PN_eq
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_ConstCompare_normShift_eq
import Theorems.hex_c2.hex_01.Thm_GlobalTheory_ConstCompare_Z_eq
import Theorems.hex_18.hex_b4.Thm_GlobalTheory_ConstCompare_lrd_eq
import Theorems.hex_64.hex_a7.Thm_GlobalTheory_ConstCompare_PU_eq
import Theorems.hex_f6.hex_2f.Thm_GlobalTheory_ConstCompare_PO_eq
import Theorems.hex_81.hex_41.Thm_GlobalTheory_ConstCompare_flipOneTwo_eq_sizeConstantAtWeight
import Theorems.hex_72.hex_7c.Thm_GlobalTheory_ConstCompare_weight_constant_eq_dimension_constant
import Theorems.hex_95.hex_9e.Thm_GlobalTheory_ConstCompare_weightAlgebra_PI4_eq_dimensionConstant_PI4
import Theorems.hex_ec.hex_92.Thm_GlobalTheory_ConstCompare_G_eq
import Theorems.hex_2d.hex_57.Thm_GlobalTheory_ConstCompare_ring_iff
import Theorems.hex_a9.hex_4b.Thm_GlobalTheory_ConstCompare_dom_iff
import Theorems.hex_56.hex_e8.Thm_GlobalTheory_ConstCompare_sizes_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_b7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_Z_eq
import Theorems.hex_b5.hex_8c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_lrd_eq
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
namespace GlobalTheory.ConstCompare
theorem _root_.solution {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) (X : WeightFamilies.Prov D) :
    (WeightAlgebra.qq D = DimensionConstantBounds.q D ∧ WeightAlgebra.g0 D = DimensionConstantBounds.g0 D ∧
      (∀ (j : ℕ) (CP : ℝ) (w : WeightFamilies.Wt D j), WeightAlgebra.cc D L CP 12 7 w = DimensionConstantBounds.c L CP (DimensionConstantBounds.degF w)) ∧
      WeightAlgebra.lamStar D = DimensionConstantBounds.LamStar D ∧ WeightAlgebra.PN D L = DimensionConstantBounds.PN L ∧ (∀ j, WeightAlgebra.n0 D j = DimensionConstantBounds.n0 D j) ∧
      WeightAlgebra.Zb D L = DimensionConstantBounds.Z L ∧ WeightAlgebra.lrd D = DimensionConstantBounds.lrd D ∧ WeightAlgebra.PU D = DimensionConstantBounds.PU D ∧ WeightAlgebra.PO D L = DimensionConstantBounds.PO L ∧
      (∀ nW, WeightAlgebra.sizeConstantAtParamsWeight D nW = DimensionConstantBounds.sizeConstantAtWeight D nW) ∧ WeightAlgebra.sizeConstantAtParamsWeight D T.nWn = DimensionConstantBounds.sizeConstantAtParamsWeight T ∧
      (∀ j, 1 ≤ j → j ≤ D.R.m → WeightAlgebra.DivisibilityWeightConstant D j = DimensionConstantBounds.DivisibilityWeightConstant D) ∧
      (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ PLam lNc, WeightAlgebra.PI4 D j PLam lNc = DimensionConstantBounds.PI4 D PLam lNc) ∧
      (∀ PLam po, WeightAlgebra.Gc L X PLam po = DimensionConstantBounds.G L X PLam po)) ∧
    (∀ CP, (∀ j, 1 ≤ j → j ≤ D.R.m → WeightAlgebra.DomAt D L j T.nWn CP) ↔ DimensionConstantBounds.Dom T CP) ∧
    (WeightAlgebra.OPO L X ↔ DimensionConstantBounds.RingBound L X) ∧
    (∀ C, (WeightAlgebra.ParA L C ∧ RowsSecond L) ↔ (DimensionConstantBounds.Sizes L C ∧ RowsFirst L C)) ∧
    (∀ CP C, ((∀ j, 1 ≤ j → j ≤ D.R.m → WeightAlgebra.DomAt D L j T.nWn CP) ∧ WeightAlgebra.OPO L X ∧ WeightAlgebra.ParA L C ∧ RowsSecond L) ↔
      (DimensionConstantBounds.Hyp T X CP C ∧ RowsFirst L C)) := by
  refine ⟨⟨q_eq D, g0_eq D, fun _ CP w => c_eq L CP w, lamStar_eq D, PN_eq L, normShift_eq D, Z_eq L, lrd_eq D, PU_eq D,
    PO_eq L, flipOneTwo_eq_sizeConstantAtWeight D, flipOneTwo_eq_sizeConstantAtWeight D _, fun _ => weight_constant_eq_dimension_constant D, fun _ => weightAlgebra_PI4_eq_dimensionConstant_PI4 D, G_eq L X⟩, dom_iff T, ring_iff L X,
    sizes_iff L, fun CP C => ?_⟩
  unfold DimensionConstantBounds.Hyp
  rw [dom_iff, ring_iff, sizes_iff]
  simp only [and_assoc]
end GlobalTheory.ConstCompare
