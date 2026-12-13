-- Prove2me | solution 1 for MindUploadingTheory.mut29_derivative_compatibility_transfers_paths
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T10:03:51.702143+00:00
-- url     : https://prove2.me/submissions/f548caa5-6be3-43e4-aeec-dd8bbfb2df05

import Definitions.hex_b0.hex_a5.Def_MUT_ControlViability
import Mathlib.Analysis.Calculus.Deriv.Comp

open MindUploadingTheory
open Set Filter

theorem solution {E F U V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace U] [TopologicalSpace V]
    (f : E → U → E) (g : F → V → F)
    (ψ : E ≃ₜ F) (ρ : U ≃ₜ V)
    (Dψ : E → E →L[ℝ] F) (Dinv : F → F →L[ℝ] E)
    (hψ : ∀ b, HasFDerivAt (fun x => ψ x) (Dψ b) b)
    (hinv : ∀ b, HasFDerivAt (fun x => ψ.symm x) (Dinv b) b)
    (hfield : ∀ b u, Dψ b (f b u) = g (ψ b) (ρ u))
    (u : ℝ → U) (x : ℝ → E) (S : Set ℝ) :
    MUT_ControlPathOn f u x S ↔
      MUT_ControlPathOn g (fun t => ρ (u t)) (fun t => ψ (x t)) S := by
  have hinverse (b : E) (v : E) : Dinv (ψ b) (Dψ b v) = v := by
    have h : HasFDerivAt (fun x : E => x) ((Dinv (ψ b)).comp (Dψ b)) b := by
      simpa [Function.comp_def] using (hinv (ψ b)).comp b (hψ b)
    exact congrArg (fun A : E →L[ℝ] E => A v) (h.unique (hasFDerivAt_id b))
  constructor
  · rintro ⟨hu, hx, hd⟩
    exact ⟨ρ.continuous.comp_continuousOn hu, ψ.continuous.comp_continuousOn hx,
      fun t ht => by
        simpa only [Function.comp_def, hfield] using
          (hψ (x t)).comp_hasDerivWithinAt t (hd t ht)⟩
  · rintro ⟨hu, hx, hd⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [Function.comp_def] using ρ.symm.continuous.comp_continuousOn hu
    · simpa [Function.comp_def] using ψ.symm.continuous.comp_continuousOn hx
    · intro t ht
      have h := (hinv (ψ (x t))).comp_hasDerivWithinAt t (hd t ht)
      rw [← hfield, hinverse] at h
      simpa [Function.comp_def] using h
