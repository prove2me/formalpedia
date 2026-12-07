-- Prove2me | solution 1 for GlobalTheory.ThK.DescB.FlagTwoDom.levi_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:56:04.607224+00:00
-- url     : https://prove2.me/submissions/ff41cffe-4299-4b2e-a088-66817a857314

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_00.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCentreLawZero
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
import Definitions.hex_b8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbSuccMulVec
import Definitions.hex_c8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneIntegralSkewHermitianTwist
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviIsoPlaneUnique
import Definitions.hex_84.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyRationalUnitary
import Definitions.hex_89.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTwo
import Definitions.hex_73.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarFundamentalDomainOneFlagTwo
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_7c.hex_1b.Thm_GlobalTheory_ThK_FlagSemi_IsProj_levi_fix
import Theorems.hex_30.hex_25.Thm_GlobalTheory_UnipCT_unip_eq
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_90.hex_40.Thm_P2M_GlobalTheory_ThK_FlagSemi_IsFrame__x_756c661e56c6
import Theorems.hex_02.hex_c5.Thm_P2M_GlobalTheory_ThK_FlagSemi_IsProj_levi___0a8def1a399d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.PlaneTwo
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.FlagTwoDom
open Matrix GlobalTheory.ThK.FlagSemi GlobalTheory.LeviUnitary
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n n₁ n₂ : ℕ}
namespace GlobalTheory.ThK.DescB.FlagTwoDom
theorem _root_.solution {Y : Spc F E n} {J₁ : Matrix (Fin n₁) (Fin n₁) E} {H : Plane E n n₁}
    {π : Matrix (Fin n₁) (Fin n) E} (hF : IsFrame σ Y.J J₁ H π) (m : UA σ Y.J) (hm : m ∈ unip σ Y H) (h : UA σ J₁) :
    hF.1.levi h * m * (hF.1.levi h)⁻¹ ∈ unip σ Y H := by
  rw [GlobalTheory.UnipCT.unip_eq] at hm ⊢
  obtain ⟨hm1, hm2⟩ := hm
  have hfix : ∀ g : UA σ J₁, mat (hF.1.levi g) *ᵥ incV F H.x = incV F H.x := fun g => hF.1.levi_fix g hF.πx
  rw [← map_inv]
  refine ⟨?_, fun z => ?_⟩
  · rw [mat_mul, mat_mul, ← mulVec_mulVec, ← mulVec_mulVec, hfix, hm1, hfix]
  · obtain ⟨a, ha⟩ := hm2 (mat h⁻¹ *ᵥ z)
    refine ⟨a, ?_⟩
    rw [mat_mul, mat_mul, ← mulVec_mulVec, ← mulVec_mulVec, hF.1.levi_ι, ha, mulVec_add, mulVec_smul, hfix,
      hF.1.levi_ι, Matrix.mulVec_mulVec z (mat h) (mat h⁻¹), mat_mul_inv, one_mulVec]
end GlobalTheory.ThK.DescB.FlagTwoDom
