-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.fg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:03:45.92881+00:00
-- url     : https://prove2.me/submissions/65b1aa23-053c-44b8-be66-fb59ad30045a

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution {L : Submodule R N} (hL : U.IsStable L) (a : ι) :
    L.FG ↔ (U.cornerPart a L).FG := by
  rw [← Module.Finite.iff_fg, ← Module.Finite.iff_fg]
  constructor
  · intro h
    have : Module.Finite R (ι → U.cornerPart a L) := Module.Finite.equiv (U.partEquiv hL a)
    exact Module.Finite.of_surjective (LinearMap.proj a : (ι → U.cornerPart a L) →ₗ[R] _)
      (fun y => ⟨Pi.single a y, by simp⟩)
  · intro h
    exact Module.Finite.equiv (U.partEquiv hL a).symm
end GlobalTheory.Morita.MatrixUnits
