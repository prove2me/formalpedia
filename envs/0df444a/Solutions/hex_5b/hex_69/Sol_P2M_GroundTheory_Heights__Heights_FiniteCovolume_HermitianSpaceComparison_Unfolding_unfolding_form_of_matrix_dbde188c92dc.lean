-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_unfolding_form_of_matrix_dbde188c92dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:31:34.242573+00:00
-- url     : https://prove2.me/submissions/2447a2c9-4e10-4ae2-9705-148b2837d5fa

import Mathlib
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_29.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingIntegral
import Definitions.hex_75.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDiscreteFundamentalDomain
import Definitions.hex_97.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PScalingLaw
import Definitions.hex_fb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualIndexFinite
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Theorems.hex_15.hex_23.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_UnfoldingIntegral_iff_forall_69c65e6184a1
import Theorems.hex_22.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_isHaarMeasure_map_realMeas_923153210244
import Theorems.hex_87.hex_09.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_realMeas_semiconj_344d24a5cdf9
import Theorems.hex_1f.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_lintegral_belowInd_655ad3e5ff18
import Theorems.hex_32.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_exponent_eq_e8f0e2f41aeb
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
import Theorems.hex_bb.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsDIntegral_equiv_46a17f8a6739
import Theorems.hex_48.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsIsotropicLine_equiv_39e8cb085546
import Theorems.hex_23.hex_36.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsLattice_equiv_9b5710ab838f
import Theorems.hex_01.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Majorant_equiv_f512e222f143
import Theorems.hex_b8.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Majorant_len_equiv_bbfadde09106
import Theorems.hex_23.hex_36.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Objects_equiv_13bcb10aba6b
import Theorems.hex_17.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_archEmbed_equiv_f5c52b27c4c8
import Theorems.hex_48.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_archLatticeGroup_equiv_5a3a37cb5603
import Theorems.hex_86.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_countBelow_equiv_5371bb2f2c5e
import Theorems.hex_16.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_dual_equiv_97ca67004b5e
import Theorems.hex_af.hex_31.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_exists_latOf_0ef0cf1193a2
import Theorems.hex_87.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_invApply_equiv_54165e2f43e2
import Theorems.hex_19.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_latticeStab_equiv_a37fba297502
import Theorems.hex_19.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_lineIndex_equiv_395af7fd725c
import Theorems.hex_01.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_massBelow_equiv_23e1ebf878b3
import Theorems.hex_9a.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_vecAt_equiv_4eae61b5c284
import Theorems.hex_4e.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_vecStabGroup_equiv_2e74b8f2769e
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
open GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
attribute [local instance] archMulAction
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E] [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
theorem _root_.solution
    (hB : ∀ (M : IndefiniteRowSideFullHecke.FiniteCovolume.Majorant (divisionPairOfAdelicFormsFaceColumnsData h v)) (D : ℕ)
      (L : Submodule (𝓞 E) (Fin N → E)) (v₀ : Fin N → E),
      IndefiniteRowSideFullHecke.FiniteCovolume.IsDIntegral (divisionPairOfAdelicFormsFaceColumnsData h v) D L → v₀ ∈ L → v₀ ≠ 0 →
      (divisionPairOfAdelicFormsFaceColumnsData h v).h v₀ v₀ = 0 →
      ∀ μ : Measure (IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v)), μ.IsHaarMeasure →
      ∀ s : Set (IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v)),
        IsFundamentalDomain (IndefiniteRowSideFullHecke.FiniteCovolume.gammaVecInf (divisionPairOfAdelicFormsFaceColumnsData h v) L v₀) s μ →
        (∫⁻ g in s, IndefiniteRowSideFullHecke.FiniteCovolume.belowInd M v₀ 1 g ∂μ) < ⊤ ∧
        ∀ t : ℝ, 0 < t → (∫⁻ g in s, IndefiniteRowSideFullHecke.FiniteCovolume.belowInd M v₀ t g ∂μ) =
          ENNReal.ofReal t ^ (2 * IndefiniteRowSideFullHecke.FiniteCovolume.fDeg E * (N - 1)) *
            ∫⁻ g in s, IndefiniteRowSideFullHecke.FiniteCovolume.belowInd M v₀ 1 g ∂μ) :
    UnfoldingIntegral.Statement h v := by
  rw [UnfoldingIntegral.iff_forall]
  intro M μ _ D La x₀ hLa hx₀ hne hiso s hs
  obtain ⟨L, rfl⟩ := exists_latOf (v := v) hLa.isLattice.smul_mem
  have hL := ((IsDIntegral.equiv (h := h) D L).1 hLa).1
  have hne' : v.equivFun x₀ ≠ 0 := fun h0 => hne (v.equivFun.injective (by rw [h0, map_zero]))
  have hiso' : (divisionPairOfAdelicFormsFaceColumnsData h v).h (v.equivFun x₀) (v.equivFun x₀) = 0 := by
    rw [HermSpace.h.equiv]
    exact hiso
  have := isHaarMeasure_map_realMeas h v μ
  have hs' : IsFundamentalDomain (IndefiniteRowSideFullHecke.FiniteCovolume.gammaVecInf (divisionPairOfAdelicFormsFaceColumnsData h v) L (v.equivFun x₀))
      (realMeas h v '' s) (μ.map (realMeas h v)) := by
    refine hs.image_of_equiv (realMeas h v).toEquiv ?_ (vecStabEquiv h v L x₀).symm.toEquiv
      (fun g x => realMeas_semiconj h v L x₀ g x)
    have := ((realMeas h v).symm.measurable.measurePreserving (μ.map (realMeas h v)))
    rw [MeasurableEquiv.map_symm_map] at this
    exact this.quasiMeasurePreserving
  obtain ⟨h1, h2⟩ := hB (majOf M) D L (v.equivFun x₀) hL hx₀ hne' hiso' (μ.map (realMeas h v))
    inferInstance _ hs'
  simp only [lintegral_belowInd, MeasurableEquiv.preimage_image] at h1 h2
  refine ⟨h1, fun t ht => ?_⟩
  rw [h2 t ht, exponent_eq (F := F) v]
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
