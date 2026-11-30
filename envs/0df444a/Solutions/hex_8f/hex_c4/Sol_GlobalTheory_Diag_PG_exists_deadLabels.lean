-- Prove2me | solution 1 for GlobalTheory.Diag.PG.exists_deadLabels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:08:50.784675+00:00
-- url     : https://prove2.me/submissions/6ce47bcc-2c21-4898-8778-552f89b29a9a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open Formalism.BasicNotions
variable (D : D7)
namespace GlobalTheory.Diag.PG
theorem _root_.solution {R : Ranks} (H : Host R) : ∃ (Lw : ℕ) (h : 2 ≤ Lw), DeadLabels (relabel H Lw h) :=
  ⟨10 * ⌈Real.logb 5 ((R.n : ℝ) * R.N R.m / R.m)⌉₊ + 20, by omega,
    ⟨0, Finset.mem_singleton_self _⟩, _, Nat.le_ceil _, le_rfl⟩
end GlobalTheory.Diag.PG
