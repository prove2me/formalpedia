-- Prove2me | solution 1 for GlobalTheory.T.pair_hyp_plane_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:33:38.753168+00:00
-- url     : https://prove2.me/submissions/18077aee-ad4c-40c9-a91e-548bb7336638

import Mathlib
import Definitions.hex_4a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairHypPlaneSplit
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_21.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairHypPlaneSplitStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_39.hex_45.Thm_GlobalTheory_ThKEvKernel_kernel_basic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' → ∀ (n₁ : ℕ) (H : Plane E n n₁), (n₁ + 2 = n ∧ form σ X.J H.x H.x = 0 ∧ form σ X.J H.y H.y = 0 ∧ form σ X.J H.x H.y = 1 ∧
          (∀ u, form σ X.J (H.ι *ᵥ u) H.x = 0 ∧ form σ X.J (H.ι *ᵥ u) H.y = 0) ∧ Function.Injective H.ι.mulVec) →
    ∀ (X₁ : Spc F E n₁) (M₁ : Model σ X₁ W) (e : Fn F n d →ₗ[ℂ] Fn F n₁ d), X₁.J = H.ιᵀ * X.J * H.ι.map σ → M₁.IsGood B.ψ →
      IsEv B M M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e →
      ∀ Ψ ∈ schA F (Fin n × Fin d), Continuous (fun h : UA σ W.J => thetaSum F (e (om (1, h) Ψ))) ∧
        (∀ γ ∈ ratU σ W.J, ∀ h, thetaSum F (e (om (1, γ * h) Ψ)) = thetaSum F (e (om (1, h) Ψ))) ∧
        ∃ (C : ℝ) (k : ℕ), ∀ h, ‖thetaSum F (e (om (1, h) Ψ))‖ ≤ C * (ht h : ℝ) ^ k := by
  first | exact @GlobalTheory.ThKEvKernel.kernel_basic | exact GlobalTheory.ThKEvKernel.kernel_basic | (intros; apply GlobalTheory.ThKEvKernel.kernel_basic <;> assumption)
end _root_.GlobalTheory.T
