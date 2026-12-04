-- Prove2me | solution 1 for GlobalTheory.AdelicScalar.zeta_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:22.994385+00:00
-- url     : https://prove2.me/submissions/e4403bfe-7e3c-4c22-9025-7429b1aa4f9a

import Mathlib
import Definitions.hex_54.hex_ba.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_MassNumeric
import Definitions.hex_48.hex_f6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostTorsionOrderLe
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_a5.hex_3e.Thm_GlobalTheory_AdelicScalar_coef_translate
import Theorems.hex_b4.hex_b6.Thm_GlobalTheory_AdelicScalar_integral_pi_eval
import Theorems.hex_97.hex_f0.Thm_GlobalTheory_AdelicScalar_rTr_mul
import Theorems.hex_10.hex_bd.Thm_GlobalTheory_AdelicScalar_sigmaFinite_haar
import Theorems.hex_e5.hex_74.Thm_GlobalTheory_AdelicScalar_tsum_eval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
open GlobalTheory GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.AdelicScalar
theorem _root_.solution {V W : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel W S} {μW : Measure (GA D W)} {𝓖 : Set (GA D W)}
    (HW : HMod (MMap M)) {N : ℝ} (hW : ∀ x y, inner ℂ x y = (N : ℂ) * ipM M μW 𝓖 (HW.e x) (HW.e y)) (θ : Datum.InfFam D)
    {J : Set (GA D W)} {χ : GA D W → ℂ} (U₁ U₂ : HW.H) (hU : HW.e U₁ ∈ Mult θ M J χ) (v : M.Vec) (K : Subgroup (GA D W))
    {X : Type} [MeasurableSpace X] (μ : Measure X) (𝓧 : Set X) (ω : GA D V × GA D W →* Module.End ℂ (X → ℂ)) (φ f : X → ℂ)
    (Fr : Frames W) (hFr : ∀ ρ b, realMat W Fr ρ b ∈ Formalism.QuantumDeterminants.UH (gramAt D W ρ)) (mR : ∀ ρ, Measure (Upq W ρ))
    (hmR : ∀ ρ, Lev.IsMinf (mR ρ)) (c0 z : ℂ)
    (hF : ∀ x ∈ GfC W, ∀ g : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ, (∀ ρ, g ρ ∈ Formalism.QuantumDeterminants.UH (gramAt D W ρ)) →
      l2 μ 𝓧 (ω (1, x * realElt θ W g) φ) φ =
        c0 * (∏ ρ, ⟪(v ρ : M.H ρ), M.rep ρ (g ρ) (v ρ : M.H ρ)⟫_ℂ) * 1 * l2 μ 𝓧 (ω (1, x) f) f)
    (hZ : ∀ v₁ v₂ : M.Vec, HasSum (fun y : FinCos W K =>
        l2 μ 𝓧 (ω (1, y.rep) f) f * starRingEnd ℂ (l2 μW 𝓖 (rTr W y.rep (HW.e U₁ v₁)) (HW.e U₂ v₂)))
      (z * starRingEnd ℂ (l2 μW 𝓖 (HW.e U₁ v₁) (HW.e U₂ v₂)))) :
    ∫ b : ∀ ρ, Upq W ρ, ∑' x : FinCos W K, l2 μ 𝓧 (ω (1, x.rep * realElt θ W fun ρ => realMat W Fr ρ (b ρ)) φ) φ *
        starRingEnd ℂ (l2 μW 𝓖 (rTr W (x.rep * realElt θ W fun ρ => realMat W Fr ρ (b ρ)) (HW.e U₁ v)) (HW.e U₂ v))
        ∂(Measure.pi mR) =
      c0 * z * starRingEnd ℂ (ipM M μW 𝓖 (HW.e U₂) (HW.e U₁)) *
        ((∏ ρ, ∫ b, ‖⟪(v ρ : M.H ρ), M.rep ρ (realMat W Fr ρ b) (v ρ : M.H ρ)⟫_ℂ‖ ^ 2 ∂(mR ρ) : ℝ) : ℂ) := by
  have := fun ρ => sigmaFinite_haar (mR ρ) (hmR ρ).1
  refine integral_pi_eval mR (fun ρ b => ⟪(v ρ : M.H ρ), M.rep ρ (realMat W Fr ρ b) (v ρ : M.H ρ)⟫_ℂ) _ c0 z _ fun b => ?_
  obtain ⟨w, h1, h2⟩ := coef_translate HW hW θ U₁ U₂ hU (fun ρ => realMat W Fr ρ (b ρ)) (fun ρ => hFr ρ _) v
  rw [← h2]
  refine tsum_eval _ _ _ _ _ (fun x => ?_) (hZ w v)
  rw [hF x.rep x.out.2 _ fun ρ => hFr ρ _, rTr_mul, h1]
end GlobalTheory.AdelicScalar
