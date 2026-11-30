-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.exists_Dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:55:33.128818+00:00
-- url     : https://prove2.me/submissions/81e76b51-a29e-43db-a895-4d01a72eef3f

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {O : Type} [CommRing O] {B : E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  {S : E.LevelData L c ell Λ r} {LL : Type} [Field LL] [Algebra O LL]
  {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (R : LevelModel S LL Ks Δ D) (s : ℕ) (hs : s < ell) (d : D) :
    ∃ e ∈ S.Dc s, R.pr s e = cstD (Ks s) d := by
  obtain ⟨e, he⟩ := R.const d
  exact ⟨e, (R.mem_Dc s hs e).mpr ⟨d, he⟩, he s hs⟩
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
