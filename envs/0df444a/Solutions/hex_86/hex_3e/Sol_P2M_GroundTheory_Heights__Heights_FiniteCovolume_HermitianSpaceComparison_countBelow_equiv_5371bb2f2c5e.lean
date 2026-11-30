-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_countBelow_equiv_5371bb2f2c5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:35:45.494192+00:00
-- url     : https://prove2.me/submissions/0c3116f7-5002-4574-96d1-0857fe74d257

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Theorems.hex_17.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_archEmbed_equiv_f5c52b27c4c8
import Theorems.hex_9a.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_vecAt_equiv_4eae61b5c284
import Theorems.hex_87.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_invApply_equiv_54165e2f43e2
import Theorems.hex_01.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Majorant_equiv_f512e222f143
import Theorems.hex_b8.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Majorant_len_equiv_bbfadde09106
import Theorems.hex_23.hex_36.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsLattice_equiv_9b5710ab838f
import Theorems.hex_16.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_dual_equiv_97ca67004b5e
import Theorems.hex_bb.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsDIntegral_equiv_46a17f8a6739
import Theorems.hex_48.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsIsotropicLine_equiv_39e8cb085546
import Theorems.hex_19.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_latticeStab_equiv_a37fba297502
import Theorems.hex_48.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_archLatticeGroup_equiv_5a3a37cb5603
import Theorems.hex_19.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_lineIndex_equiv_395af7fd725c
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
variable {h v}
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
namespace countBelow
theorem _root_.solution (M : Majorant h v) (VV : Set (Fin N → E)) (g : archUnitary h v) (t : ℝ) :
    FiniteCovolume.countBelow M (v.equivFun ⁻¹' VV) g t =
      IndefiniteRowSideFullHecke.FiniteCovolume.countBelow (majOf M) VV t (realEquiv h v g) := by
  have hset : {x ∈ v.equivFun ⁻¹' VV | M.len (invApply g (vecAt v x)) < t} =
      v.equivFun ⁻¹' {y | y ∈ VV ∧
        (majOf M).norm (IndefiniteRowSideFullHecke.FiniteCovolume.gAct (realEquiv h v g)⁻¹
          (IndefiniteRowSideFullHecke.FiniteCovolume.realVec y)) < t} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Majorant.len.equiv, invApply.equiv,
      vecAt.equiv]
  unfold FiniteCovolume.countBelow IndefiniteRowSideFullHecke.FiniteCovolume.countBelow
  rw [hset, Set.encard_preimage_of_injective_subset_range v.equivFun.injective
    (by rw [v.equivFun.surjective.range_eq]; exact Set.subset_univ _)]
end countBelow
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
