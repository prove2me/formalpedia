-- Prove2me | solution 1 for GlobalTheory.T.hecke_hyperbolic_plane_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:15:16.779072+00:00
-- url     : https://prove2.me/submissions/2baa60c6-725c-4815-bc6a-318205cd857d

import Mathlib
import Definitions.hex_d6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeHyperbolicPlaneResidue
import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_70.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeHyperbolicPlaneResidueStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9e.hex_fe.Thm_GlobalTheory_LocTypeStep_hasLocType_alphaSpan
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.LocTypeGood
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hcm : IsCMExt F E σ) (α β : Chr F E) (v : Pl F) (τ : E →ₐ[F] Fv F v), NotRealPow τ α β →
    IsHecke F E α → IsHecke F E β → ∀ kα : ℕ, ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range α kα →
    ∀ (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁), n = n₁ + 2 → form σ W.J H.x H.x = 0 →
    form σ W.J H.y H.y = 0 → form σ W.J H.x H.y = 1 →
    (∀ u, form σ W.J (H.ι *ᵥ u) H.x = 0 ∧ form σ W.J (H.ι *ᵥ u) H.y = 0) → H.ιᵀ * W.J * H.ι.map σ = W₁.J →
    ∀ (εW : F) (hermW : ∀ i j, σ (W.J j i) = algebraMap F E εW * W.J i j) (hJW : IsUnit (W.J.map τ).det)
      (ε₁ : F) (herm₁ : ∀ i j, σ (W₁.J j i) = algebraMap F E ε₁ * W₁.J i j) (hJ₁ : IsUnit (W₁.J.map τ).det)
      (x x' : ℕ) (eW : Fin (x + 2 + x') ≃ Fin n) (e₁ : Fin (x + x') ≃ Fin n₁) (Kh : Set (UA σ W.J))
      (S : Submodule ℂ (UA σ W.J → ℂ)),
      (∀ f ∈ S, Continuous f ∧ ∀ γ ∈ ratU σ W.J, ∀ z, f (γ * z) = f z) →
      (∀ f ∈ S, HasLocType hcm τ W.J εW hermW hJW eW (chrW α τ) (chrW β τ) f) →
      ∀ g ∈ alphaSpan W₁ H α β ((x' : ℝ) / 2) (((x + 2 : ℕ) : ℝ) / 2) Kh S,
        HasLocType hcm τ W₁.J ε₁ herm₁ hJ₁ e₁ (chrW α τ) (chrW β τ) g := by
  first | exact @GlobalTheory.LocTypeStep.hasLocType_alphaSpan | exact GlobalTheory.LocTypeStep.hasLocType_alphaSpan | (intros; apply GlobalTheory.LocTypeStep.hasLocType_alphaSpan <;> assumption)
end _root_.GlobalTheory.T
