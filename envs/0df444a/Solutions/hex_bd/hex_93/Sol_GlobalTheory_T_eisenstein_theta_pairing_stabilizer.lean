-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_theta_pairing_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:31:10.687563+00:00
-- url     : https://prove2.me/submissions/a8a65247-6633-47ef-8747-f64eef0fff51

import Mathlib
import Definitions.hex_27.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinThetaPairingStabilizer
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_a7.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinThetaPairingStabilizerStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_ConeSmallMero_ct_mero
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip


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
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ X om om', IsTriple B G X om om' → ∀ K : Subgroup (UA σ G.V'.J), IsStab B K →
    ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ Eis : ℂ → UA σ G.V'.J → ℂ, GlobalTheory.ConeSmall.IsEisSer K H.x Eis →
    GlobalTheory.ConeSmallCT.EisGood b Eis → ∀ (μ₁ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ₁.IsHaarMeasure →
    IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ₁ → μ₁ 𝓕 = 1 → ∀ h,
      (∀ s₀ : ℂ, MeromorphicAt (fun s => ∫ u in 𝓕, GlobalTheory.ConeSmallCT.Bint G.M' om' Φ' Eis s (u.1 * h) ∂μ₁) s₀) ∧
      AnalyticAt ℂ (fun s => ∫ u in 𝓕, GlobalTheory.ConeSmallCT.Bint G.M' om' Φ' Eis s (u.1 * h) ∂μ₁) (-((((b + 2 : ℕ) : ℂ) - 1) / 2)) := by
  first | exact @GlobalTheory.ConeSmallMero.ct_mero | exact GlobalTheory.ConeSmallMero.ct_mero | (intros; apply GlobalTheory.ConeSmallMero.ct_mero <;> assumption)
end _root_.GlobalTheory.T
