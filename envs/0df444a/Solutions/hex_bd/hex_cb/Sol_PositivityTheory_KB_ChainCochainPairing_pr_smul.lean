-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.pr_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:34:17.640588+00:00
-- url     : https://prove2.me/submissions/69dac335-e9a0-4738-b058-964e4869ce34

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
import Theorems.hex_11.hex_47.Thm_PositivityTheory_KB_ChainCochainPairing_cons_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}
namespace PositivityTheory.KB.ChainCochainPairing
theorem _root_.solution {H : Type} [Monoid H] [MulAction H Y] (h : H) (n : ℕ) (F F' : (Fin (n + 1) → Y) → ℝ)
    (hF : ∀ x, F (fun j => h • x j) = F' x) (a b : Fin n → Y) :
    pr n F (fun j => h • a j) (fun j => h • b j) = pr n F' a b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pr]
    rw [cons_smul, hF]
    congr 1
    exact ih (fun x => F (Fin.cons (h • a 0) x)) (fun x => F' (Fin.cons (a 0) x))
      (fun x => by rw [cons_smul, hF]) (Fin.tail a) (Fin.tail b)
end PositivityTheory.KB.ChainCochainPairing
