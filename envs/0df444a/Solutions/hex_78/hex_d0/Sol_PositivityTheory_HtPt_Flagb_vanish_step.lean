-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.vanish_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:26:49.399901+00:00
-- url     : https://prove2.me/submissions/6d50ceca-3cf0-4af3-8fc0-e663cb8b7551

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {o Ω L : Type} [CommRing o] [Field Ω] [Algebra o Ω] {A : Subalgebra o Ω} [AddCommGroup L] [Module Ω L]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution {r : ℕ} (b : Fin r → L) (i : ℕ) (w : Module.Dual Ω L) :
    (∀ e ∈ flagStep Ω b i, w e = 0) ↔ ∀ j : Fin r, (j : ℕ) < i → w (b j) = 0 := by
  refine ⟨fun h j hj => h _ (Submodule.subset_span ⟨j, hj, rfl⟩), fun h e he => ?_⟩
  have : flagStep Ω b i ≤ LinearMap.ker w := Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)
  exact this he
end PositivityTheory.HtPt.Flagb
