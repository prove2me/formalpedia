-- Prove2me | solution 1 for WassMMSE.FW.eq_6_10
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T20:45:15.278574+00:00
-- url     : https://prove2.me/submissions/37a88ab5-5742-4470-9ebd-f8d2b5d7c187

import Mathlib
import Definitions.hex_02.hex_2f.Def_WassMMSE_FW_Setting

open WassMMSE.FW

open scoped RealInnerProductSpace


theorem solution
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (_hS : IsBlockFeasibleSet S Sk) (_hf : IsConvexDiffObjective S f)
    (_hF : IsInexactOracle S f F δ)
    {βm1 τ ζ : ℝ} {s : ℕ → BlockSpace K d} {βt ηt : ℕ → ℝ}
    (hrun : IsFAFWRun S f F βm1 τ ζ s βt ηt) {fstar : ℝ} (_hfstar : IsLeast (f '' S) fstar) :
    ∀ t : ℕ, f (s (t + 1)) - fstar
      ≤ -(ηt t * fwGap f F (s t)) + βt t * ηt t ^ 2 / 2 * ‖fwDirection F (s t)‖ ^ 2
          + (f (s t) - fstar) := by
  intro t
  obtain ⟨⟨j, hj, haccept, hfirst⟩, hstep, hnext⟩ := hrun.2.2.2.2 t
  unfold LineSearchAccepts at haccept
  rw [← hstep, ← hnext] at haccept
  nlinarith only [haccept]


#print axioms solution
