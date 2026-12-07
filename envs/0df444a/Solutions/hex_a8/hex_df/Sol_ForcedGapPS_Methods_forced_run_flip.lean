-- Prove2me | solution 1 for ForcedGapPS.Methods.forced_run_flip
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:17:34.167+00:00
-- url     : https://prove2.me/submissions/034c4c63-2a93-4f41-894b-c7f4433a7188

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
import Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap

open Matrix

open ForcedGapPS.Methods in
theorem solution {M N K : ℕ} (dec : Decoder N K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) (e0 : Fin N → ZMod 2) (h0 : dec.baseline D σ = some e0) (i : Fin K)
    (e : Fin N → ZMod 2) (hi : dec.forcedRun D σ e0 i = some e) :
    D.H *ᵥ e = σ ∧ (D.A *ᵥ e) i ≠ (D.A *ᵥ e0) i := by
  have hv := dec.valid _ _ e hi
  have key : (D.modified i).H *ᵥ e = appendBit (D.H *ᵥ e) ((D.A *ᵥ e) i) := by
    funext r
    refine Fin.lastCases ?_ (fun r => ?_) r <;>
      simp [DecodingProblem.modified, appendBit, Matrix.mulVec, Matrix.of_apply]
  rw [key] at hv
  refine ⟨funext fun r => ?_, ?_⟩
  · have := congrFun hv r.castSucc; simpa [appendBit] using this
  · have h2 := congrFun hv (Fin.last M)
    simp only [appendBit, Fin.snoc_last] at h2
    rw [h2]
    intro h
    have h' : (1 : ZMod 2) = 0 := by linear_combination h
    exact absurd h' (by decide)
