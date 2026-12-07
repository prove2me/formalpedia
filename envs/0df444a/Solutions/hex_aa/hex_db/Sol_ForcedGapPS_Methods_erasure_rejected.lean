-- Prove2me | solution 1 for ForcedGapPS.Methods.erasure_rejected
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:18:23.659484+00:00
-- url     : https://prove2.me/submissions/3fc249ab-5ca4-4867-9797-4544f890a0fe

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
import Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap

open Matrix

open ForcedGapPS.Methods in
theorem solution {M N K : ℕ} (dec : Decoder N K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) (h0 : dec.baseline D σ = none) (T : ℝ) (hT : 0 < T) :
    dec.gap D σ = 0 ∧ dec.Rejects D σ T := by
  have hf : dec.found D σ = ∅ := by
    unfold Decoder.found; rw [h0]
  have hc : dec.classes D σ = ∅ := by
    unfold Decoder.classes; rw [hf]; rfl
  have hg : dec.gap D σ = 0 := by
    unfold Decoder.gap; rw [if_pos hc]
  refine ⟨hg, ?_⟩
  unfold Decoder.Rejects
  rw [hg]; exact_mod_cast hT
