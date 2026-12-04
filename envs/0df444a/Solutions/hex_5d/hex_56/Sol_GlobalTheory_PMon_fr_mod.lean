-- Prove2me | solution 1 for GlobalTheory.PMon.fr_mod
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:14:58.515892+00:00
-- url     : https://prove2.me/submissions/8a428248-343c-44af-a2a6-1f69db1a01ea

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open GlobalTheory GlobalTheory.PMon
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
variable (P)
theorem solution {r : ℕ} {c : ↥(MaximalUnramifiedExtension l)} (h : fr l r c = c) (m : ℕ) : fr l (m % r) c = fr l m c := by
  have h' : (frobUr l ^ r) c = c := h
  have key : ∀ k : ℕ, (frobUr l ^ (r * k)) c = c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, AlgHom.mul_apply, h', ih]
  show (frobUr l ^ (m % r)) c = (frobUr l ^ m) c
  conv_rhs => rw [← Nat.mod_add_div m r, pow_add, AlgHom.mul_apply, key]
