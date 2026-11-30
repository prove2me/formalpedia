-- Prove2me | solution 1 for GlobalTheory.ConjTypeW.lowK_neg_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:08:33.938393+00:00
-- url     : https://prove2.me/submissions/4c9f2f1d-932d-49fa-9040-b4ab4e6b2aa9

import Mathlib
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_45.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCTypeWConj
import Theorems.hex_55.hex_4f.Thm_GlobalTheory_ConjTypeW_lowK_allPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ConjTypeW
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {k : ℕ}
namespace GlobalTheory.ConjTypeW
theorem _root_.solution (u : Fin k → ℝ) :
    Formalism.QuantumDeterminants.lowK (allPos k) (fun i => -u (Fin.rev i)) = fun a => -Formalism.QuantumDeterminants.lowK (allPos k) u (Fin.rev a) := by
  funext a
  rw [lowK_allPos, lowK_allPos, Fin.val_rev, Nat.cast_sub a.2]
  push_cast
  ring
end GlobalTheory.ConjTypeW
