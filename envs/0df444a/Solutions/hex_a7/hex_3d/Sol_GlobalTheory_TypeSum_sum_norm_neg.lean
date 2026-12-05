-- Prove2me | solution 1 for GlobalTheory.TypeSum.sum_norm_neg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:47:19.051207+00:00
-- url     : https://prove2.me/submissions/f2bf3e8b-11cc-4103-92fc-6d30ed564dfb

import Mathlib
import Definitions.hex_a3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IterateOnePlusCasOfEq
import Definitions.hex_30.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CaspowExpand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.TypeSum
open GlobalTheory.LowTypeDetermined
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
theorem solution (L : List (ℂ × List (Mx n))) (f : List (Mx n) → List (Mx n)) :
    ((L.map fun u => ((-u.1, f u.2) : ℂ × List (Mx n))).map fun u => ‖u.1‖).sum = (L.map fun u => ‖u.1‖).sum := by
  simp [List.map_map, Function.comp_def]
