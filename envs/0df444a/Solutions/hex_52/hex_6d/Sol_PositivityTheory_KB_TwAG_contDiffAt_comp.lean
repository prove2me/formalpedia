-- Prove2me | solution 1 for PositivityTheory.KB.TwAG.contDiffAt_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:44:20.838896+00:00
-- url     : https://prove2.me/submissions/ccdd81ad-53e0-4d7a-bac3-fce3a071106b

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_3f.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_ContDiffAtComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology ContinuousAlternatingMap
open scoped ContDiff
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwAG
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {q : ℕ}
namespace PositivityTheory.KB.TwAG
theorem _root_.solution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {α : X → V [⋀^Fin q]→L[ℝ] ℝ}
    {A : X → V →L[ℝ] V} {x : X} (β : V [⋀^Fin q]→L[ℝ] ℝ) (hA : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun y => β.compContinuousLinearMap (A y)) x := by
  have hdiff : ContDiff ℝ ∞ (fun B : V →L[ℝ] V => β.compContinuousLinearMap B) := by
    let M := ContinuousMultilinearMap ℝ (fun _ : Fin q => V) ℝ
    haveI : FiniteDimensional ℝ M := Module.Finite.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ) (A := ℝ) :
        M →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin q => V) ℝ)
      ContinuousMultilinearMap.toMultilinearMap_injective
    let ι : (V [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] M :=
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM (𝕜 := ℝ) ℝ).toLinearMap
    have hι : LinearMap.ker ι = ⊥ :=
      LinearMap.ker_eq_bot.2 ContinuousAlternatingMap.toContinuousMultilinearMap_injective
    obtain ⟨g, hg⟩ := ι.exists_leftInverse_of_injective hι
    let G : M →L[ℝ] (V [⋀^Fin q]→L[ℝ] ℝ) := ⟨g, LinearMap.continuous_of_finiteDimensional g⟩
    have key : (fun B : V →L[ℝ] V => β.compContinuousLinearMap B) = fun B =>
        G (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin q => V) (fun _ : Fin q => V) ℝ (fun _ => B) β.toContinuousMultilinearMap) := by
      funext B
      rw [ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear_apply_apply]
      exact (LinearMap.congr_fun hg (β.compContinuousLinearMap B)).symm
    rw [key]
    have hd : ContDiff ℝ ∞ (fun B : V →L[ℝ] V => fun _ : Fin q => B) :=
      contDiff_pi.2 fun _ => contDiff_id
    have h1 : ContDiff ℝ ∞ (fun B : V →L[ℝ] V =>
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin q => V) (fun _ : Fin q => V) ℝ (fun _ => B)) :=
      (ContinuousMultilinearMap.contDiff _).comp hd
    have h2 := (ContinuousLinearMap.apply ℝ M β.toContinuousMultilinearMap).contDiff.comp h1
    exact G.contDiff.comp h2
  exact hdiff.contDiffAt.comp x hA
end PositivityTheory.KB.TwAG
