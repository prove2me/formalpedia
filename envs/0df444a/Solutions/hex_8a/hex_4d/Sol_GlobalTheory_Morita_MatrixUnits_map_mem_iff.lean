-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.map_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:03:18.638258+00:00
-- url     : https://prove2.me/submissions/c8a84340-fa05-4af6-84ca-54f66b36fd70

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
variable {σ : R →+* R} (F : N →ₛₗ[σ] N)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution (a : ι) (hF : ∀ i j x, F (U.E i j x) = U.E i j (F x)) {L : Submodule R N} (hL : U.IsStable L) :
    (∀ x ∈ L, F x ∈ L) ↔ ∀ y ∈ U.cornerPart a L, U.cornerMap F a hF y ∈ U.cornerPart a L := by
  constructor
  · intro h y hy; exact h _ hy
  · intro h x hx
    refine U.mem_of_forall hL a fun i => ?_
    rw [← hF]
    exact h ⟨U.E a i x, U.apply_mem_corner a i x⟩ (hL a i x hx)
end GlobalTheory.Morita.MatrixUnits
