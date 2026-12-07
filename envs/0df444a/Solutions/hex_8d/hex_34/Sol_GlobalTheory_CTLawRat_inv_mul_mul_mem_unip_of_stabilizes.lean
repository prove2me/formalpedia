-- Prove2me | solution 1 for GlobalTheory.CTLawRat.inv_mul_mul_mem_unip_of_stabilizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:20:35.447917+00:00
-- url     : https://prove2.me/submissions/566ebb5b-300b-4b70-b050-dc8206731b21

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_38.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBis
import Definitions.hex_5e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkew
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_2a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatIsLevi
import Theorems.hex_fd.hex_c4.Thm_GlobalTheory_CTLevi_mat_inv_mulVec
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_30.hex_25.Thm_GlobalTheory_UnipCT_unip_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CTLawRat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.CTLawRat
theorem _root_.solution {d d₁ : ℕ} {W : Spc F E d} {H : Plane E d d₁} (s u : UA σ W.J) (t : (AE F E)ˣ)
    (hx : mat s *ᵥ incV F H.x = t.1 • incV F H.x)
    (hι : ∀ z, ∃ z', mat s *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z')
    (hu : u ∈ unip σ W H) : s⁻¹ * u * s ∈ unip σ W H := by
  rw [GlobalTheory.UnipCT.unip_eq] at hu ⊢
  obtain ⟨hu1, hu2⟩ := hu
  have hx' : mat s⁻¹ *ᵥ incV F H.x = (t⁻¹).1 • incV F H.x := by
    have := GlobalTheory.CTLevi.mat_inv_mulVec s ((t⁻¹).1 • incV F H.x)
    rw [Matrix.mulVec_smul, hx, smul_smul, Units.inv_mul, one_smul] at this
    exact this
  refine ⟨?_, fun z => ?_⟩
  · show mat (s⁻¹ * u * s) *ᵥ incV F H.x = incV F H.x
    rw [GlobalTheory.UnipCT.mat_mul', GlobalTheory.UnipCT.mat_mul', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_smul, hu1, Matrix.mulVec_smul, hx', smul_smul, Units.mul_inv, one_smul]
  · obtain ⟨z', hz'⟩ := hι z
    obtain ⟨a, ha⟩ := hu2 z'
    refine ⟨a * (t⁻¹).1, ?_⟩
    show mat (s⁻¹ * u * s) *ᵥ (incM F H.ι *ᵥ z) = _
    rw [GlobalTheory.UnipCT.mat_mul', GlobalTheory.UnipCT.mat_mul', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz', ha,
      Matrix.mulVec_add, Matrix.mulVec_smul, hx', ← hz', GlobalTheory.CTLevi.mat_inv_mulVec, smul_smul]
end GlobalTheory.CTLawRat
