-- Prove2me | solution 1 for GlobalTheory.T.constant_term_unipotent_integral_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:37.108503+00:00
-- url     : https://prove2.me/submissions/fd626e8b-1428-4177-8a22-0eaddd31a6f9

import Mathlib
import Definitions.hex_45.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CtfRatNormaliser
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_0d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralAltBis
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_63.hex_ba.Thm_GlobalTheory_CtTyp_ctf_rat_normaliser
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ f : UA σ G.W.J → ℂ, Continuous f → (∀ γ ∈ ratU σ G.W.J, ∀ h, f (γ * h) = f h) → ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ γ ∈ ratU σ G.W.J, (∀ u ∈ unip σ G.W H', γ * u * γ⁻¹ ∈ unip σ G.W H' ∧ γ⁻¹ * u * γ ∈ unip σ G.W H') → ∀ g, GlobalTheory.CtTyp.ctf H' μ 𝓕 f (γ * g) = GlobalTheory.CtTyp.ctf H' μ 𝓕 f g := by
  first | exact @GlobalTheory.CtTyp.ctf_rat_normaliser | exact GlobalTheory.CtTyp.ctf_rat_normaliser | (intros; apply GlobalTheory.CtTyp.ctf_rat_normaliser <;> assumption)
end _root_.GlobalTheory.T
