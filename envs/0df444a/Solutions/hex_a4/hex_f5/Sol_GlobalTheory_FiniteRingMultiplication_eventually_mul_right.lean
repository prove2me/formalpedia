-- Prove2me | solution 1 for GlobalTheory.FiniteRingMultiplication.eventually_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:16:42.917579+00:00
-- url     : https://prove2.me/submissions/ab9a1b64-44ef-4898-a118-102b1ea735c8

import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameterStatement
import Definitions.hex_51.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquivStatement
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemOfCoeffRealStatement
import Definitions.hex_8b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPolynomialDegreeLeRankStatement
import Definitions.hex_0a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPolynomialCoefficientsEqStatement
import Mathlib
import Definitions.hex_72.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenLevelGroupFiniteAdelic
import Definitions.hex_25.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormsEqKilledByGroupAlgebraStatement
import Definitions.hex_f5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeHeckeKilledCorrespondMatchingIsoStatement
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevelsStatement
import Definitions.hex_2f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugateStatement
import Definitions.hex_67.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqualStatement
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicitiesStatement
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrameStatement
import Definitions.hex_30.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometryStatement
import Definitions.hex_0c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicIsometryMatchingFramesStatement
import Definitions.hex_5d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMulRight
import Theorems.hex_23.hex_32.Thm_GlobalTheory_FiniteRingMultiplication_isOpen_intAd
import Theorems.hex_66.hex_2b.Thm_GlobalTheory_FiniteRingMultiplication_exists_nat_mul_int
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_DoubleCosetComm_InDC_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.FiniteRingMultiplication
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
namespace GlobalTheory.FiniteRingMultiplication
theorem _root_.solution (N : ℕ) (hN : N ≠ 0) (c : E ⊗[F] FiniteAdeleRing (𝓞 F) F) :
    ∀ᶠ a in 𝓝 (0 : FiniteAdeleRing (𝓞 F) F), c * ((1 : E) ⊗ₜ[F] a) ∈ multN F E N := by
  induction c using TensorProduct.induction_on with
  | zero => exact Eventually.of_forall fun a => by rw [zero_mul]; exact zero_mem _
  | add c d hc hd =>
    filter_upwards [hc, hd] with a h1 h2
    rw [add_mul]; exact add_mem h1 h2
  | tmul e u =>
    obtain ⟨m, hm, hme⟩ := exists_nat_mul_int E e
    set w : F := ((N : F) * (m : F))⁻¹ with hw
    have hc : Continuous fun a : FiniteAdeleRing (𝓞 F) F => (algebraMap F _ w * u) * a := continuous_const.mul continuous_id
    have h0 : (fun a : FiniteAdeleRing (𝓞 F) F => (algebraMap F _ w * u) * a) ⁻¹' (Formalism.UG.intAd F : Set _) ∈ 𝓝 0 :=
      ((isOpen_intAd F).preimage hc).mem_nhds (by
        show (algebraMap F _ w * u) * 0 ∈ Formalism.UG.intAd F
        rw [mul_zero]; exact zero_mem _)
    filter_upwards [h0] with a ha
    refine ⟨(((m : E) * e) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * ((1 : E) ⊗ₜ[F] ((algebraMap F _ w * u) * a)),
      mul_mem (Subring.subset_closure (Or.inl ⟨⟨_, hme⟩, rfl⟩)) (Subring.subset_closure (Or.inr ⟨⟨_, ha⟩, rfl⟩)), ?_⟩
    have hN' : (N : F) ≠ 0 := by exact_mod_cast hN
    have hm' : (m : F) ≠ 0 := by exact_mod_cast hm
    have e1 : (N : E ⊗[F] FiniteAdeleRing (𝓞 F) F) = algebraMap F _ (N : F) := (map_natCast _ _).symm
    have e2 : (m : E) * e = (m : F) • e := by rw [Algebra.smul_def, map_natCast]
    rw [e1, e2, ← Algebra.smul_def, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc,
      ← Algebra.smul_def, mul_one, mul_one, one_mul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, smul_smul]
    have : (N : F) * (m : F) * w = 1 := by rw [hw]; field_simp
    rw [this, one_smul]
end GlobalTheory.FiniteRingMultiplication
