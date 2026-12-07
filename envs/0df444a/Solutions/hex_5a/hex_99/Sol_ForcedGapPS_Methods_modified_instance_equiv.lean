-- Prove2me | solution 1 for ForcedGapPS.Methods.modified_instance_equiv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:14:07.040272+00:00
-- url     : https://prove2.me/submissions/8a4fe4e3-b657-4ce3-a62e-b42bb0b3b8ca

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

open Matrix

open ForcedGapPS.Methods in
theorem solution {M N K : ℕ} (D : DecodingProblem M N K) (i : Fin K)
    (σ : Fin M → ZMod 2) (b : ZMod 2) (e : Fin N → ZMod 2) :
    (D.modified i).H *ᵥ e = appendBit σ b ↔ D.H *ᵥ e = σ ∧ (D.A *ᵥ e) i = b := by
  have key : (D.modified i).H *ᵥ e = appendBit (D.H *ᵥ e) ((D.A *ᵥ e) i) := by
    funext r
    refine Fin.lastCases ?_ (fun r => ?_) r <;>
      simp [DecodingProblem.modified, appendBit, Matrix.mulVec, Matrix.of_apply]
  rw [key]
  constructor
  · intro h
    refine ⟨funext fun r => ?_, ?_⟩
    · have := congrFun h r.castSucc; simpa [appendBit] using this
    · have := congrFun h (Fin.last M); simpa [appendBit] using this
  · rintro ⟨h1, h2⟩; rw [h1, h2]
