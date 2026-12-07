-- Prove2me | solution 1 for GlobalTheory.WtClass.exists_equiv_VV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:55:18.938949+00:00
-- url     : https://prove2.me/submissions/2519d300-cd87-44e5-b74a-1ffb702f2e7d

import Mathlib
import Definitions.hex_77.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightHighestWeightExistsUniqueAntitoneStatement
import Definitions.hex_23.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightPolyMatrixMultiplicativeStatement
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolynomialRepGLComplexAlgebraicWeightEvalPointStatement
import Definitions.hex_b5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBorelEigenvectorOfPolynomialRepGLComplexStatement
import Definitions.hex_8d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRationalPointOrbitAlgebraicWeight
import Definitions.hex_54.hex_e3.Def_Formalism_LocalToGlobal_Columns_MtAdWtIrr
import Definitions.hex_f9.hex_7f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixEx
import Definitions.hex_41.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixLine
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulVecEqProdSmul
import Definitions.hex_4a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicWeightDominantIsoExists
import Theorems.hex_83.hex_74.Thm_GlobalTheory_WtClass_iso_of_hwAt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_e7.hex_96.Thm_Formalism_L2_Col_tenWt_hwAt
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_f2.hex_35.Thm_Formalism_MainNotions_ExistsIdealDenominator_conj_conj
import Theorems.hex_2e.hex_c4.Thm_Formalism_MainNotions_LatticeVariant_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_70.hex_cc.Thm_GlobalTheory_AlgWtHW_conj_conj
import Theorems.hex_8a.hex_34.Thm_GlobalTheory_GalChar_conj_conj
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_da.hex_4d.Thm_GlobalTheory_T_algWeight_highestWeight_exists_unique_antitone
import Theorems.hex_f4.hex_36.Thm_PI_UnitaryGroupMassFormula_HwConjInf_conj_conj
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_69.hex_d7.Thm_highest_weight_fixed_exists
import Theorems.hex_65.hex_60.Thm_highest_weight_fixed_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WtClass
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW Filter Topology
open Formalism.BasicNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Col
namespace GlobalTheory.WtClass
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (ι : Type) [Fintype ι]
    (emb : ι → L →+* ℂ), Function.Injective emb → (∀ t t', emb t ≠ ComplexEmbedding.conjugate (emb t')) →
    (∀ σ : L →+* ℂ, ∃ t, σ = emb t ∨ σ = ComplexEmbedding.conjugate (emb t)) → ∀ a : NG.AlgWt L n,
    ∃ (lam : ι → DomWeight n) (T : a.W ≃ₗ[ℂ] VV ℂ lam), ∀ (γ : ReciprocityTheory.Aut.GQ L n) (γ₀ : GL (Fin n) L),
      (((γ : GAf L n) : GL (Fin n) (ReciprocityTheory.Aut.AL L)) : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L)) =
        (γ₀ : Matrix (Fin n) (Fin n) L).map Algebra.TensorProduct.includeLeftRingHom →
      ∀ x, T (a.ρ γ x) = rhoVr emb lam γ₀ (T x) := by
  intro L _ _ _ n ι _ emb hinj hcm hall a
  classical
  have hinj' := mtwConj_injective emb hinj
  have hcm' := mtwConj_cm emb hcm
  have hall' : ∀ σ : L →+* ℂ, ∃ t, σ = mtwConj emb t ∨ σ = ComplexEmbedding.conjugate (mtwConj emb t) := fun σ => by
    obtain ⟨t, h | h⟩ := hall σ
    · exact ⟨t, Or.inr (by rw [h, mtwConj, conj_conj])⟩
    · exact ⟨t, Or.inl h⟩
  choose mu hmu using fun τ => (GlobalTheory.T.algWeight_highestWeight_exists_unique_antitone L n a (mtwConj emb τ)).1.exists
  let lam : ι → DomWeight n := fun τ => ⟨mu τ, (GlobalTheory.T.algWeight_highestWeight_exists_unique_antitone L n a (mtwConj emb τ)).2 _ (hmu τ)⟩
  have hirr : TenIrr (mtwConj (mtwConj emb)) lam :=
    tenIrr_of' highest_weight_fixed_exists highest_weight_fixed_line _ (mtwConj_injective _ hinj') (mtwConj_cm _ hcm') lam
  obtain ⟨T, hT⟩ := iso_of_hwAt (mtwConj emb) hinj' hcm' hall' a (tenWt (mtwConj emb) lam hirr) mu hmu
    (fun τ => tenWt_hwAt (mtwConj emb) hinj' hcm' lam hirr τ)
  refine ⟨lam, T, fun γ γ₀ hγ x => ?_⟩
  obtain rfl := mtwRat_eq_of_match γ γ₀ hγ
  refine (hT γ x).trans ?_
  show tenRep (mtwConj emb) lam γ (T x) = _
  rw [← mtRep_eq_tenRep]
  rfl
end GlobalTheory.WtClass
