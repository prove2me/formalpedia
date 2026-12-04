-- Prove2me | solution 1 for GlobalTheory.HopfOrderCheck.hasColen_not_unique_without_guard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:31:22.681046+00:00
-- url     : https://prove2.me/submissions/96059f85-df4a-40f0-a9f4-e2d5208d0e37

import Mathlib
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_HasColenNotUniqueWithoutGuard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HopfOrderCheck
open ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace GlobalTheory.HopfOrderCheck
theorem _root_.solution (v : Valuation C NNReal) (t : C) (ht : t ≠ 0) :
    HasColen C v (⊤ : Submodule C (Unit → C)) (v t) := by
  refine ⟨Matrix.of fun _ _ => t, ?_, by simp⟩
  symm
  rw [eq_top_iff]
  intro f _
  refine (Submodule.mem_span_range_iff_exists_fun C).mpr ⟨fun _ => f () / t, ?_⟩
  ext x
  simp [ht]
end GlobalTheory.HopfOrderCheck
