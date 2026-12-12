-- Prove2me | solution 1 for HILL.PRG.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:19:58.589022+00:00
-- url     : https://prove2.me/submissions/68d76985-0107-40a5-8417-5c21e9dcb96a

import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions
import Theorems.hex_af.hex_40.Thm_HILL_PRG_auxiliary_goldreich_levin
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Definitions.hex_49.hex_f4.Def_PricingWithTips3DM_0b2f8d1d07e5b5a6b6ac84b8
import Definitions.hex_81.hex_a1.Def_PricingWithTips3DM_693ce23dec6dc45ed34c4fb1
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Induction
import Mathlib.Data.List.TakeDrop
import Definitions.hex_46.hex_07.Def_PricingWithTips3DM_d8886977e67d59ff4f35de9d
import Definitions.hex_91.hex_23.Def_PricingWithTips3DM_3799fd79c9b0b4d68c438353
import Definitions.hex_23.hex_d5.Def_PricingWithTips3DM_4901b5edb9039a7b71dab674
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-
TM2 subroutines, basic bounds and uniform-tape identities adapted from
kmehltretter82, Prove2Me submission 60ed1103-ce11-4840-9993-39c0c8f7a32d
for HILL.PRG.false_entropy_to_pseudoentropy_with_gap (Apache-2.0).
The leakage argument below uses an injection from successful recoveries with extra choices of preimage and independent slack bits into successful inversion trials.
-/
namespace HILL.PRG.MachineContracts

/-- Escape data bits so a zero at a token boundary terminates a word. -/
def quoteBits (w : Bits) : Bits :=
  w.flatMap (fun b => [true, b])

/-- Every word, including an empty word, pays for one delimiter. -/
def encodeWords (ws : List Bits) : Bits :=
  ws.flatMap (fun w => quoteBits w ++ [false])

/-- A new word-level subroutine compiler; not a finite-alphabet symbol map. -/
def BatchCallsContract : Prop :=
  ∀ (M : Bits → Bits), PolyTimeComputable M →
    ∃ B : Bits → Bits, PolyTimeComputable B ∧
      ∀ (n a : ℕ) (xs : List Bits),
        B (encAdvice n a (encodeWords xs)) =
          encodeWords (xs.map (fun x => M (encAdvice n a x)))

end HILL.PRG.MachineContracts
namespace HILL.PRG.UnpairArithmetic

theorem decode_eq_unpair {t r m : ℕ}
    (hEq : t * t + r = m) (hLe : r ≤ 2 * t) :
    (if r < t then (r, t) else (t, r - t)) = Nat.unpair m := by
  let decoded : ℕ × ℕ := if r < t then (r, t) else (t, r - t)
  have hCode : Nat.pair decoded.1 decoded.2 = m := by
    dsimp [decoded]
    split_ifs with hR
    · simpa only [Nat.pair, Prod.fst, Prod.snd, if_pos hR] using hEq
    · have hSub : ¬ t < r - t := by omega
      simp only [Nat.pair, if_neg hSub]
      omega
  change decoded = Nat.unpair m
  calc
    decoded = Nat.unpair (Nat.pair decoded.1 decoded.2) := by simp
    _ = Nat.unpair m := congrArg Nat.unpair hCode

theorem decoded_sum_le {t r m : ℕ}
    (hEq : t * t + r = m) (hLe : r ≤ 2 * t) :
    let decoded := if r < t then (r, t) else (t, r - t)
    decoded.1 + decoded.2 ≤ m := by
  dsimp only
  rw [decode_eq_unpair hEq hLe]
  exact Nat.unpair_add_le m

theorem state_bounds {t r g m : ℕ}
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    t ≤ m ∧ r ≤ 2 * m ∧ g ≤ 2 * m := by
  have ht : t ≤ t * t := by
    cases t with
    | zero => simp
    | succ t => nlinarith
  constructor
  · omega
  constructor <;> omega

theorem token_step_invariant {t r g m : ℕ}
    (hEq : t * t + r = m) (hGap : r + (g + 1) = 2 * t) :
    t * t + (r + 1) = m + 1 ∧ (r + 1) + g = 2 * t := by
  constructor <;> omega

theorem rollover_invariant {t r m : ℕ}
    (hEq : t * t + r = m) (hR : r = 2 * t) :
    (t + 1) * (t + 1) + 0 = m + 1 ∧ 0 + (r + 2) = 2 * (t + 1) := by
  constructor
  · nlinarith
  · omega

theorem reset_cost_le {t r g m : ℕ}
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    r + 4 ≤ 2 * (m + 1) + 2 := by
  have hr := (state_bounds hEq hGap).2.1
  omega

/-- The budget for n remaining ticks when q tokens have already been processed.
The constant c controls a per-tick allowance of 2*q+c+1. -/
def walkBudget (c q n : ℕ) : ℕ := n * (2 * q + n + c)

theorem walkBudget_zero (c q : ℕ) : walkBudget c q 0 = 0 := by
  simp [walkBudget]

theorem walkBudget_succ (c q n : ℕ) :
    walkBudget c q (n + 1) = 2 * q + c + 1 + walkBudget c (q + 1) n := by
  simp only [walkBudget]
  ring

theorem walkBudget_three_succ (q n : ℕ) :
    walkBudget 3 q (n + 1) = (2 * (q + 1) + 2) + walkBudget 3 (q + 1) n := by
  simp only [walkBudget]
  ring

theorem walkBudget_le_square (c q n : ℕ) :
    walkBudget c q n ≤ (q + n + c) ^ 2 := by
  unfold walkBudget
  nlinarith

theorem walkBudget_from_zero (c n : ℕ) :
    walkBudget c 0 n = n * (n + c) := by
  simp [walkBudget]

end HILL.PRG.UnpairArithmetic


/-! ## Source component: HILL416_UnpairMachine.lean -/

/-!
# A concrete unary decoder for Mathlib's natural pairing

The input bits are ignored; their number is decoded.  The result consists of
two terminated unary fields.  All work counters are stacks of Boolean tokens,
and the machine has a fixed finite set of labels and control states.
-/

set_option backward.isDefEq.respectTransparency.types false

namespace HILL.PRG.UnpairMachine

open Turing StateTransition UnpairArithmetic

noncomputable section

inductive Tape
  | input | root | remainder | gap | first | second | output
  deriving DecidableEq, Fintype

inductive Label
  | walk | reset | clearGap | compare | clearSecond | moveRemainder | moveRoot
  | emitSecond | emitFirst
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (l : Label) : Stmt :=
  .load (fun _ => none) (.goto (fun _ => l))

private def push (t : Tape) (b : Bool) (next : Stmt) : Stmt :=
  .push t (fun _ => b) next

private def token (t : Tape) (next : Stmt) : Stmt := push t true next

/-- Pop one token, remembering only whether the stack was empty. -/
private def has (t : Tape) (empty item : Stmt) : Stmt :=
  .pop t (fun _ b => b) (.branch Option.isSome item empty)

private def program : Label → Stmt
  | .walk =>
    has .input (jump .clearGap)
      (has .gap (token .root (jump .reset))
        (token .remainder (jump .walk)))
  | .reset =>
    has .remainder (token .gap (token .gap (jump .walk)))
      (token .gap (jump .reset))
  | .clearGap => has .gap (jump .compare) (jump .clearGap)
  | .compare =>
    has .root (jump .clearSecond)
      (has .remainder (token .root (jump .moveRoot))
        (token .first (token .second (jump .compare))))
  | .clearSecond => has .second (jump .moveRemainder) (jump .clearSecond)
  | .moveRemainder =>
    has .remainder (push .output false (jump .emitSecond))
      (token .second (jump .moveRemainder))
  | .moveRoot =>
    has .root (push .output false (jump .emitSecond))
      (token .second (jump .moveRoot))
  | .emitSecond =>
    has .second (push .output false (jump .emitFirst))
      (token .output (jump .emitSecond))
  | .emitFirst =>
    has .first (.load (fun _ => none) .halt)
      (token .output (jump .emitFirst))

private abbrev step := TM2.step program

private def unary (n : ℕ) : Bits := List.replicate n true

private def stk (xs : Bits) (t r g a b : ℕ) (out : Bits) : Tape → Bits
  | .input => xs
  | .root => unary t
  | .remainder => unary r
  | .gap => unary g
  | .first => unary a
  | .second => unary b
  | .output => out

private def cfg (l : Label) (xs : Bits) (t r g a b : ℕ) (out : Bits) : Cfg :=
  ⟨some l, none, stk xs t r g a b out⟩

private def done (out : Bits) : Cfg := ⟨none, none, stk [] 0 0 0 0 0 out⟩

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .walk
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n

private def one {x y : Cfg} (h : step x = some y) : Run x y 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def seq {a b c : Cfg} {m n : ℕ}
    (x : Run a b m) (y : Run b c n) : Run a c (m + n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private theorem walk_token (bit : Bool) (xs : Bits) (t r g : ℕ) :
    step (cfg .walk (bit :: xs) t r (g + 1) 0 0 []) =
      some (cfg .walk xs t (r + 1) g 0 0 []) := by
  (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))

private theorem walk_rollover (bit : Bool) (xs : Bits) (t r : ℕ) :
    step (cfg .walk (bit :: xs) t r 0 0 0 []) =
      some (cfg .reset xs (t + 1) r 0 0 0 []) := by
  (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))

private theorem walk_end (t r g : ℕ) :
    step (cfg .walk [] t r g 0 0 []) =
      some (cfg .clearGap [] t r g 0 0 []) := by
  (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))

private def resetRun (xs : Bits) (t r g : ℕ) :
    Run (cfg .reset xs t r g 0 0 [])
      (cfg .walk xs t 0 (g + r + 2) 0 0 []) (r + 1) := by
  induction r generalizing g with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ r ih =>
    have h : step (cfg .reset xs t (r + 1) g 0 0 []) =
        some (cfg .reset xs t r (g + 1) 0 0 []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (g + 1))

private def clearGapRun (t r g a b : ℕ) (out : Bits) :
    Run (cfg .clearGap [] t r g a b out)
      (cfg .compare [] t r 0 a b out) (g + 1) := by
  induction g with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ g ih =>
    have h : step (cfg .clearGap [] t r (g + 1) a b out) =
        some (cfg .clearGap [] t r g a b out) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private theorem unary_append_token (n : ℕ) (out : Bits) :
    unary n ++ true :: out = unary (n + 1) ++ out := by
  simp [unary, List.replicate_add, List.append_assoc]

private def emitFirstRun (a : ℕ) (out : Bits) :
    Run (cfg .emitFirst [] 0 0 0 a 0 out)
      (done (unary a ++ out)) (a + 1) := by
  induction a generalizing out with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ a ih =>
    have h : step (cfg .emitFirst [] 0 0 0 (a + 1) 0 out) =
        some (cfg .emitFirst [] 0 0 0 a 0 (true :: out)) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [unary_append_token, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (true :: out))

private def emitSecondRun (a b : ℕ) (out : Bits) :
    Run (cfg .emitSecond [] 0 0 0 a b out)
      (done (unary a ++ false :: (unary b ++ out))) (a + b + 2) := by
  induction b generalizing out with
  | zero =>
    have h : step (cfg .emitSecond [] 0 0 0 a 0 out) =
        some (cfg .emitFirst [] 0 0 0 a 0 (false :: out)) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [unary, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (emitFirstRun a (false :: out))
  | succ b ih =>
    have h : step (cfg .emitSecond [] 0 0 0 a (b + 1) out) =
        some (cfg .emitSecond [] 0 0 0 a b (true :: out)) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [unary_append_token, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (true :: out))

/-- The two terminated unary fields used by the HILL advice encoding. -/
def pairFields (a b : ℕ) : Bits := encAdvice a b []

/-- Decode the input length, without assuming that its bits are all `true`. -/
def decodeWord (w : Bits) : Bits :=
  pairFields (Nat.unpair w.length).1 (Nat.unpair w.length).2

private def moveRemainderRun (r a b : ℕ) :
    Run (cfg .moveRemainder [] 0 r 0 a b [])
      (done (pairFields a (b + r))) (a + b + 2 * r + 3) := by
  induction r generalizing b with
  | zero =>
    have h : step (cfg .moveRemainder [] 0 0 0 a b []) =
        some (cfg .emitSecond [] 0 0 0 a b [false]) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [pairFields, encAdvice, enc, unary,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (emitSecondRun a b [false])
  | succ r ih =>
    have h : step (cfg .moveRemainder [] 0 (r + 1) 0 a b []) =
        some (cfg .moveRemainder [] 0 r 0 a (b + 1) []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    have hr := seq (one h) (ih (b + 1))
    have hout : b + 1 + r = b + (r + 1) := by omega
    rw [hout] at hr
    exact relax hr (by omega)

private def moveRootRun (t a b : ℕ) :
    Run (cfg .moveRoot [] t 0 0 a b [])
      (done (pairFields a (b + t))) (a + b + 2 * t + 3) := by
  induction t generalizing b with
  | zero =>
    have h : step (cfg .moveRoot [] 0 0 0 a b []) =
        some (cfg .emitSecond [] 0 0 0 a b [false]) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [pairFields, encAdvice, enc, unary,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (emitSecondRun a b [false])
  | succ t ih =>
    have h : step (cfg .moveRoot [] (t + 1) 0 0 a b []) =
        some (cfg .moveRoot [] t 0 0 a (b + 1) []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    have hr := seq (one h) (ih (b + 1))
    have hout : b + 1 + t = b + (t + 1) := by omega
    rw [hout] at hr
    exact relax hr (by omega)

private def clearSecondRun (r a b : ℕ) :
    Run (cfg .clearSecond [] 0 r 0 a b [])
      (cfg .moveRemainder [] 0 r 0 a 0 []) (b + 1) := by
  induction b with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ b ih =>
    have h : step (cfg .clearSecond [] 0 r 0 a (b + 1) []) =
        some (cfg .clearSecond [] 0 r 0 a b []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def compareFields (t r a b : ℕ) : Bits :=
  if r < t then pairFields (a + r) (b + t)
  else pairFields (a + t) (r - t)

private def compareRun (t r a b : ℕ) :
    Run (cfg .compare [] t r 0 a b [])
      (done (compareFields t r a b)) (5 * (t + r) + 2 * a + 2 * b + 10) := by
  induction t generalizing r a b with
  | zero =>
    have h : step (cfg .compare [] 0 r 0 a b []) =
        some (cfg .clearSecond [] 0 r 0 a b []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    have hr := seq (one h) (seq (clearSecondRun r a b) (moveRemainderRun r a 0))
    apply relax (by simpa [compareFields] using hr)
    omega
  | succ t ih =>
    cases r with
    | zero =>
      have h : step (cfg .compare [] (t + 1) 0 0 a b []) =
          some (cfg .moveRoot [] (t + 1) 0 0 a b []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
      have hr := seq (one h) (moveRootRun (t + 1) a b)
      apply relax (by simpa [compareFields] using hr)
      omega
    | succ r =>
      have h : step (cfg .compare [] (t + 1) (r + 1) 0 a b []) =
          some (cfg .compare [] t r 0 (a + 1) (b + 1) []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
      have hr := seq (one h) (ih r (a + 1) (b + 1))
      apply relax (by simpa [compareFields, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hr)
      omega

private theorem compareFields_decode (m t r g : ℕ)
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    compareFields t r 0 0 = pairFields (Nat.unpair m).1 (Nat.unpair m).2 := by
  have hp := decode_eq_unpair hEq (show r ≤ 2 * t by omega)
  by_cases hrt : r < t
  · simpa [compareFields, hrt] using
      congrArg (fun p : ℕ × ℕ => pairFields p.1 p.2) hp
  · simpa [compareFields, hrt] using
      congrArg (fun p : ℕ × ℕ => pairFields p.1 p.2) hp

private def finishRun (m t r g : ℕ)
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    Run (cfg .walk [] t r g 0 0 [])
      (done (pairFields (Nat.unpair m).1 (Nat.unpair m).2)) (20 * m + 32) := by
  have hr := seq (one (walk_end t r g))
    (seq (clearGapRun t r g 0 0 []) (compareRun t r 0 0))
  rw [compareFields_decode m t r g hEq hGap] at hr
  apply relax hr
  obtain ⟨ht, hr, hg⟩ := state_bounds hEq hGap
  omega

/-- The work stacks satisfy `t*t+r=m` and `r+g=2*t` after `m` input bits.
The proof consumes the remaining input and then proves the exact output. -/
private def decodeRun (xs : Bits) (m t r g : ℕ)
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    Run (cfg .walk xs t r g 0 0 [])
      (done (pairFields (Nat.unpair (m + xs.length)).1
        (Nat.unpair (m + xs.length)).2))
      ((xs.length + 1) * (20 * (m + xs.length) + 32)) := by
  induction xs generalizing m t r g with
  | nil => simpa using finishRun m t r g hEq hGap
  | cons bit xs ih =>
    obtain ⟨ht, hr, hg⟩ := state_bounds hEq hGap
    have hlen : m + 1 + xs.length = m + (bit :: xs).length := by
      simp [Nat.add_comm, Nat.add_left_comm]
    cases g with
    | zero =>
      obtain ⟨heq', hgap'⟩ := rollover_invariant hEq (show r = 2 * t by omega)
      have hreset := resetRun xs (t + 1) r 0
      simp only [Nat.zero_add] at hreset
      have hrun := seq (one (walk_rollover bit xs t r))
        (seq hreset (ih (m + 1) (t + 1) 0 (r + 2) heq' hgap'))
      rw [hlen] at hrun
      apply relax hrun
      simp only [List.length_cons]
      nlinarith
    | succ g =>
      obtain ⟨heq', hgap'⟩ := token_step_invariant hEq hGap
      have hrun := seq (one (walk_token bit xs t r g))
        (ih (m + 1) t (r + 1) g heq' hgap')
      rw [hlen] at hrun
      apply relax hrun
      simp only [List.length_cons]
      nlinarith

private def time : Polynomial ℕ :=
  (Polynomial.X + 1) * (Polynomial.C 20 * Polynomial.X + Polynomial.C 32)

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) :
    initList machine w = cfg .walk w 0 0 0 0 0 [] := by
  refine cfg_eq (c := initList machine w) (d := cfg .walk w 0 0 0 0 0 []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk, unary]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk, unary]

/-- An explicit finite TM2 machine, with bound `(n+1)*(20*n+32)`,
computes the two unary fields of `Nat.unpair` of the input length. -/
theorem decodeWord_polytime : PolyTimeComputable decodeWord := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((decodeWord w).map id))
    (time.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq, decodeWord, time, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    Nat.zero_add] using decodeRun w 0 0 0 0 (by omega) (by omega)

@[simp] theorem decodeWord_eq (w : Bits) :
    decodeWord w = encAdvice (Nat.unpair w.length).1 (Nat.unpair w.length).2 [] := rfl

theorem decodeWord_of_length_pair (w : Bits) (a b : ℕ)
    (h : w.length = Nat.pair a b) :
    decodeWord w = encAdvice a b [] := by
  simp [decodeWord, pairFields, h]

end

end HILL.PRG.UnpairMachine
namespace HILL.PRG.HybridTape

theorem mem_cube_length (w : Bits) (n : ℕ) :
    w ∈ cube n ↔ w.length = n := by
  constructor
  · intro hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  · intro hw
    subst n
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

theorem cube_nonempty (n : ℕ) : (cube n).Nonempty :=
  ⟨List.replicate n false, (mem_cube_length _ _).2 (List.length_replicate ..)⟩

theorem uniformProb_congr_on {α : Type*} [DecidableEq α]
    (S : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ S, P x ↔ Q x) :
    uniformProb S P = uniformProb S Q := by
  unfold uniformProb
  rw [Finset.filter_congr h]

theorem uniformProb_image_of_injOn {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (hf : Set.InjOn f (S : Set α))
    (P : β → Prop) [DecidablePred P] :
    uniformProb (S.image f) P = uniformProb S (fun x => P (f x)) := by
  have hf' : Set.InjOn f ((S.filter (fun x => P (f x))) : Set α) := by
    intro x hx y hy hxy
    exact hf (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  unfold uniformProb
  rw [Finset.filter_image, Finset.card_image_iff.mpr hf', Finset.card_image_iff.mpr hf]

theorem append_injOn (m n : ℕ) :
    Set.InjOn (fun q : Bits × Bits => q.1 ++ q.2)
      (((cube m).product (cube n)) : Set (Bits × Bits)) := by
  intro x hx y hy hxy
  have hx' := (mem_cube_length x.1 m).1 (Finset.mem_product.mp hx).1
  have hy' := (mem_cube_length y.1 m).1 (Finset.mem_product.mp hy).1
  obtain ⟨hl, hr⟩ := List.append_inj hxy (hx'.trans hy'.symm)
  exact Prod.ext hl hr

theorem cube_append_image (m n : ℕ) :
    ((cube m).product (cube n)).image (fun q : Bits × Bits => q.1 ++ q.2) =
      cube (m + n) := by
  ext w
  constructor
  · intro hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hq
    apply (mem_cube_length _ _).2
    simp only [List.length_append, (mem_cube_length _ _).1 hu, (mem_cube_length _ _).1 hv]
  · intro hw
    have hlen := (mem_cube_length w (m + n)).1 hw
    refine Finset.mem_image.mpr ⟨(w.take m, w.drop m), ?_, List.take_append_drop m w⟩
    apply Finset.mem_product.mpr
    constructor
    · apply (mem_cube_length _ _).2
      simp only [List.length_take, hlen, Nat.min_eq_left (Nat.le_add_right m n)]
    · apply (mem_cube_length _ _).2
      simp only [List.length_drop, hlen, Nat.add_sub_cancel_left]

/-- Two contiguous tape blocks are exactly independent uniform bit strings. -/
theorem uniformProb_split (m n : ℕ) (P : Bits → Bits → Prop)
    [DecidableRel P] :
    uniformProb (cube (m + n)) (fun r => P (r.take m) (r.drop m)) =
      uniformProb ((cube m).product (cube n)) (fun q => P q.1 q.2) := by
  classical
  rw [← cube_append_image m n]
  rw [uniformProb_image_of_injOn _ _ (append_injOn m n)]
  apply uniformProb_congr_on
  intro q hq
  have hlen := (mem_cube_length q.1 m).1 (Finset.mem_product.mp hq).1
  simp only [← hlen, List.take_left, List.drop_left]

theorem uniformProb_product_left {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (hT : T.Nonempty)
    (P : α → Prop) [DecidablePred P] :
    uniformProb (S.product T) (fun q => P q.1) = uniformProb S P := by
  have hfilter : (S.product T).filter (fun q => P q.1) = (S.filter P).product T := by
    ext q
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hs, ht⟩, hp⟩
      exact ⟨⟨hs, hp⟩, ht⟩
    · rintro ⟨⟨hs, hp⟩, ht⟩
      exact ⟨⟨hs, ht⟩, hp⟩
  unfold uniformProb
  rw [hfilter]
  simp only [Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hT.card_ne_zero)

/-- Extra independent padding is irrelevant to an event using only a prefix. -/
theorem uniformProb_take_add (m n : ℕ) (P : Bits → Prop) [DecidablePred P] :
    uniformProb (cube (m + n)) (fun r => P (r.take m)) = uniformProb (cube m) P := by
  have h := uniformProb_split m n (fun x _ => P x)
  exact h.trans (uniformProb_product_left _ _ (cube_nonempty n) P)

/-- The padding identity uses only a bound on the tape length, not its computability. -/
theorem uniformProb_take_of_le (m L : ℕ) (h : m ≤ L)
    (P : Bits → Prop) [DecidablePred P] :
    uniformProb (cube L) (fun r => P (r.take m)) = uniformProb (cube m) P := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact uniformProb_take_add m d P

end HILL.PRG.HybridTape
section HILL416_WordCodecs

namespace HILL.PRG.WordCodecs

open MachineContracts CLRS.Chapter34.Turing.PolyBuilder

private def unquoteSpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := false
  action dataBit bit := if dataBit then ([bit], false) else ([], bit)
  finish _ := []

/-- Drop word separators and undo the bit escaping in a framed stream. -/
def unquoteWords : Bits → Bits := rewriteStatefulFlatMap unquoteSpec

theorem unquoteWords_polytime : PolyTimeComputable unquoteWords :=
  ⟨statefulFlatMap_computableInPolyTime unquoteSpec⟩

private theorem unquote_quote (w suffix : Bits) :
    rewriteStatefulFlatMapFrom unquoteSpec false (quoteBits w ++ suffix) =
      w ++ rewriteStatefulFlatMapFrom unquoteSpec false suffix := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    change b :: rewriteStatefulFlatMapFrom unquoteSpec false (quoteBits rest ++ suffix) = _
    rw [ih]
    rfl

theorem unquoteWords_encodeWords (w : List Bits) :
    unquoteWords (encodeWords w) = w.flatten := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [show encodeWords (x :: xs) = quoteBits x ++ false :: encodeWords xs by
      simp [encodeWords, List.append_assoc]]
    change rewriteStatefulFlatMapFrom unquoteSpec false
      (quoteBits x ++ false :: encodeWords xs) = x ++ xs.flatten
    rw [unquote_quote]
    exact congrArg (x ++ ·) ih

private def parameterSpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := true
  action active bit := if active && bit then ([true], true) else ([], false)
  finish _ := []

/-- Read the first unary field. -/
def unaryParameter : Bits → Bits := rewriteStatefulFlatMap parameterSpec

theorem unaryParameter_polytime : PolyTimeComputable unaryParameter :=
  ⟨statefulFlatMap_computableInPolyTime parameterSpec⟩

private theorem parameterSpec_inactive (w : Bits) :
    rewriteStatefulFlatMapFrom parameterSpec false w = [] := by
  induction w with
  | nil => rfl
  | cons b rest ih => exact ih

private theorem parameterSpec_replicate (n : ℕ) (w : Bits) :
    rewriteStatefulFlatMapFrom parameterSpec true (List.replicate n true ++ w) =
      List.replicate n true ++ rewriteStatefulFlatMapFrom parameterSpec true w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (true :: ·) ih

theorem unaryParameter_replicate (n : ℕ) (w : Bits) :
    unaryParameter (List.replicate n true ++ false :: w) = List.replicate n true := by
  unfold unaryParameter rewriteStatefulFlatMap
  change rewriteStatefulFlatMapFrom parameterSpec true
    (List.replicate n true ++ false :: _) = _
  rw [parameterSpec_replicate]
  change List.replicate n true ++ rewriteStatefulFlatMapFrom parameterSpec false _ = _
  simp [parameterSpec_inactive]

theorem unaryParameter_encAdvice (n a : ℕ) (w : Bits) :
    unaryParameter (encAdvice n a w) = List.replicate n true :=
  unaryParameter_replicate n (List.replicate a true ++ false :: w)

private def headerSpec (preserve : Bool) : StatefulFlatMapSpec (Fin 3) Bool Bool where
  initial := 0
  action mode bit :=
    if mode = 2 then (if preserve then [] else [bit], mode)
    else (if preserve then [bit] else [], if bit then mode else mode + 1)
  finish _ := []

/-- Keep one side of the split after the second unary field. -/
def splitAdviceHeader (preserve : Bool) : Bits → Bits :=
  rewriteStatefulFlatMap (headerSpec preserve)

theorem splitAdviceHeader_polytime (preserve : Bool) :
    PolyTimeComputable (splitAdviceHeader preserve) :=
  ⟨statefulFlatMap_computableInPolyTime (headerSpec preserve)⟩

private theorem headerSpec_replicate (preserve : Bool) (mode : Fin 3) (hn : mode ≠ 2)
    (n : ℕ) (w : Bits) :
    rewriteStatefulFlatMapFrom (headerSpec preserve) mode (List.replicate n true ++ w) =
      (if preserve then List.replicate n true else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) mode w := by
  induction n with
  | zero => cases preserve <;> rfl
  | succ n ih =>
    cases preserve <;>
      simp [List.replicate_succ, rewriteStatefulFlatMapFrom, headerSpec, hn] at ih ⊢ <;>
      rw [ih]

private theorem headerSpec_payload (preserve : Bool) (w : Bits) :
    rewriteStatefulFlatMapFrom (headerSpec preserve) 2 w = if preserve then [] else w := by
  induction w with
  | nil => cases preserve <;> rfl
  | cons b rest ih =>
    cases preserve <;>
      simp [rewriteStatefulFlatMapFrom, headerSpec] at ih ⊢ <;>
      rw [ih]

theorem splitAdviceHeader_encAdvice (preserve : Bool) (n a : ℕ) (w : Bits) :
    splitAdviceHeader preserve (encAdvice n a w) = if preserve then encAdvice n a [] else w := by
  unfold splitAdviceHeader rewriteStatefulFlatMap
  change rewriteStatefulFlatMapFrom (headerSpec preserve) 0
    (List.replicate n true ++ false :: (List.replicate a true ++ false :: w)) = _
  rw [headerSpec_replicate preserve 0 (by decide)]
  have hOne :
      rewriteStatefulFlatMapFrom (headerSpec preserve) 0
        (false :: (List.replicate a true ++ false :: w)) =
      (if preserve then [false] else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) 1 (List.replicate a true ++ false :: w) := by
    cases preserve <;> rfl
  have hTwo : rewriteStatefulFlatMapFrom (headerSpec preserve) 1 (false :: w) =
      (if preserve then [false] else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) 2 w := by
    cases preserve <;> rfl
  rw [hOne, headerSpec_replicate preserve 1 (by decide), hTwo, headerSpec_payload]
  cases preserve <;> simp [encAdvice, enc]

/-- Serial calls with the encoded inputs and unframed concatenated outputs. -/
theorem plainBatchCalls_of_batchCalls (hBatch : BatchCallsContract)
    (M : Bits → Bits) (hM : PolyTimeComputable M) :
    ∃ Q : Bits → Bits, PolyTimeComputable Q ∧
      ∀ n a (xs : List Bits),
        Q (encAdvice n a (encodeWords xs)) =
          (xs.map fun x => M (encAdvice n a x)).flatten := by
  obtain ⟨B, ⟨hB⟩, hEq⟩ := hBatch M hM
  obtain ⟨hU⟩ := unquoteWords_polytime
  refine ⟨unquoteWords ∘ B, Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch hB hU, ?_⟩
  intro n a ws
  rw [Function.comp_apply, hEq n a ws, unquoteWords_encodeWords]

end HILL.PRG.WordCodecs

end HILL416_WordCodecs

section HILL416_RepeatInput

namespace HILL.PRG

open CLRS.Chapter34.Turing.PolyBuilder WordCodecs
open Turing.TM2Comp

private def bitToFrame (b : Bool) : UnaryFrameSym := if b then .tick else .separator
private def frameToBit (s : UnaryFrameSym) : Bool := s == .tick

private theorem frameToBit_bitToFrame (b : Bool) : frameToBit (bitToFrame b) = b := by
  cases b <;> rfl

private def symbolMap {A B : Type} (f : A → B) : LoopBody A B :=
  ⟨fun x => [f x], fun _ => 1, fun _ => by simp⟩

private theorem symbolMap_apply {A B : Type} (f : A → B) (xs : List A) :
    xs.flatMap (symbolMap f).emit = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x :: ·) ih

/-- Concatenate two complete outputs by running both evaluators on the same input. -/
theorem polytime_append {f g : Bits → Bits} (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (fun w => f w ++ g w) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let encoder := boundedLoop_computableInPolyTime (symbolMap bitToFrame)
  let decoder := boundedLoop_computableInPolyTime (symbolMap frameToBit)
  let left := Classical.choice (TM2ComputableInPolyTime.comp_scratch F encoder)
  let right := Classical.choice (TM2ComputableInPolyTime.comp_scratch G encoder)
  let pair := unaryFrameSameInputConcat_computableInPolyTime left right
  have full := TM2ComputableInPolyTime.comp_scratch pair decoder
  have hRound (w : Bits) : (w.map bitToFrame).map frameToBit = w := by
    simp [List.map_map, Function.comp_def, frameToBit_bitToFrame]
  simpa only [Levin2003.PolyTimeComputable, Function.comp_def, symbolMap_apply, List.map_append, hRound]
    using full

theorem polytime_comp {f g : Bits → Bits} (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (g ∘ f) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact TM2ComputableInPolyTime.comp_scratch F G

private def terminateSpec : StatefulFlatMapSpec Unit Bool Bool where
  initial := ()
  action _ b := ([b], ())
  finish _ := [false]

private theorem terminateSpec_apply (w : Bits) :
    rewriteStatefulFlatMap terminateSpec w = w ++ [false] := by
  unfold rewriteStatefulFlatMap
  induction w with
  | nil => rfl
  | cons b rest ih =>
    change b :: rewriteStatefulFlatMapFrom terminateSpec () rest = b :: (rest ++ [false])
    exact congrArg (b :: ·) ih

theorem polytime_append_false : PolyTimeComputable (fun w : Bits => w ++ [false]) := by
  have he : PolyTimeComputable (rewriteStatefulFlatMap terminateSpec) :=
    ⟨statefulFlatMap_computableInPolyTime terminateSpec⟩
  exact (funext terminateSpec_apply) ▸ he

def unaryField (T : ℕ → ℕ) (w : Bits) : Bits :=
  List.replicate (T (unaryParameter w).length) true ++ [false]

theorem unaryField_polytime {T : ℕ → ℕ} (hT : PTimeParam T) :
    PolyTimeComputable (unaryField T) :=
  polytime_comp (polytime_comp unaryParameter_polytime hT.2) polytime_append_false

theorem unaryField_encAdvice (T : ℕ → ℕ) (n a : ℕ) (x : Bits) :
    unaryField T (encAdvice n a x) = List.replicate (T n) true ++ [false] := by
  simp only [unaryField, unaryParameter_encAdvice, List.length_replicate]

/-- Attach the computed block width and count to an input, ahead of its original header. -/
def prepareRepeatInput (T k : ℕ → ℕ) (w : Bits) : Bits :=
  unaryField T w ++ unaryField k w ++ w

theorem prepareRepeatInput_polytime {T k : ℕ → ℕ} (hT : PTimeParam T) (hk : PTimeParam k) :
    PolyTimeComputable (prepareRepeatInput T k) := by
  have hid : PolyTimeComputable (id : Bits → Bits) :=
    ⟨Turing.idComputableInPolyTime (id : Bits → List Bool)⟩
  exact polytime_append (polytime_append (unaryField_polytime hT) (unaryField_polytime hk)) hid

theorem prepareRepeatInput_encAdvice (T k : ℕ → ℕ) (n a : ℕ) (x : Bits) :
    prepareRepeatInput T k (encAdvice n a x) = encAdvice (T n) (k n) (encAdvice n a x) := by
  simp only [prepareRepeatInput, unaryField, unaryParameter_encAdvice, List.length_replicate]
  simp [encAdvice, enc, List.append_assoc]

end HILL.PRG

end HILL416_RepeatInput

section HILL416_BlockFormatter

set_option backward.isDefEq.respectTransparency.types false

namespace HILL.PRG.BlockFormatter

open Turing StateTransition MachineContracts

noncomputable section

inductive Tape
  | input | widthA | widthB | count | outRev | output
  deriving DecidableEq, Fintype

inductive HeaderField
  | width | count | parameter | advice
  deriving DecidableEq, Fintype

inductive Label
  | read (field : HeaderField)
  | next (side : Bool)
  | block (side : Bool)
  | clearInput | clearA | clearB | reverseOutput
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (label : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => label))

private def write (t : Tape) (b : Bool) (next : Stmt) : Stmt := .push t (fun _ => b) next

private def pop (t : Tape) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  .pop t (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (bit true) (bit false)) empty)

private def has (t : Tape) (empty item : Stmt) : Stmt := pop t empty (fun _ => item)

private def active (side : Bool) : Tape := if side then .widthB else .widthA

private def afterHeader : HeaderField → Label
  | .width => .read .count
  | .count => .read .parameter
  | .parameter => .read .advice
  | .advice => .next false

private def readTrue : HeaderField → Stmt
  | .width => write .widthA true (jump (.read .width))
  | .count => write .count true (jump (.read .count))
  | .parameter => write .outRev true (jump (.read .parameter))
  | .advice => write .outRev true (jump (.read .advice))

private def readEnd (field : HeaderField) : Stmt :=
  match field with
  | .width | .count => jump (afterHeader field)
  | .parameter | .advice => write .outRev false (jump (afterHeader field))

private def emitBit (b : Bool) (next : Stmt) : Stmt :=
  write .outRev true (write .outRev b next)

private def program : Label → Stmt
  | .read field => pop .input (readEnd field) (fun b => if b then readTrue field else readEnd field)
  | .next s => has .count (jump .clearInput) (jump (.block s))
  | .block s =>
    has (active s) (write .outRev false (jump (.next !s)))
      (write (active !s) true
        (pop .input (emitBit false (jump (.block s))) (fun b => emitBit b (jump (.block s)))))
  | .clearInput => has .input (jump .clearA) (jump .clearInput)
  | .clearA => has .widthA (jump .clearB) (jump .clearA)
  | .clearB => has .widthB (jump .reverseOutput) (jump .clearB)
  | .reverseOutput =>
    pop .outRev (.load (fun _ => none) .halt) (fun b => write .output b (jump .reverseOutput))

private abbrev step := TM2.step program

private def stk (input a b count rev out : Bits) : Tape → Bits
  | .input => input
  | .widthA => a
  | .widthB => b
  | .count => count
  | .outRev => rev
  | .output => out

private def cfg (l : Label) (input a b count rev out : Bits) : Cfg :=
  ⟨some l, none, stk input a b count rev out⟩

private def done (out : Bits) : Cfg := ⟨none, none, stk [] [] [] [] [] out⟩

private def bankCfg (l : Label) (side : Bool) (input live spare count rev : Bits) : Cfg :=
  if side then cfg l input spare live count rev [] else cfg l input live spare count rev []

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .read .width
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n

private def one {x y : Cfg} (h : step x = some y) : Run x y 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def seq {a b c : Cfg} {m n : ℕ} (x : Run a b m) (y : Run b c n) : Run a c (m+n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private theorem read_width (xs a b count rev out : Bits) :
    step (cfg (.read .width) (true :: xs) a b count rev out) =
      some (cfg (.read .width) xs (true :: a) b count rev out) := by
  (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem read_count (xs a b count rev out : Bits) :
    step (cfg (.read .count) (true :: xs) a b count rev out) =
      some (cfg (.read .count) xs a b (true :: count) rev out) := by
  (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem copy_header (field : HeaderField) (hf : field = .parameter ∨ field = .advice)
    (xs a b count rev out : Bits) :
    step (cfg (.read field) (true :: xs) a b count rev out) =
      some (cfg (.read field) xs a b count (true :: rev) out) := by
  rcases hf with rfl | rfl <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem finish_header (field : HeaderField) (xs a b count rev out : Bits) :
    step (cfg (.read field) (false :: xs) a b count rev out) =
      some (cfg (afterHeader field) xs a b count
        (if field = .parameter ∨ field = .advice then false :: rev else rev) out) := by
  cases field <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem finish_missing_header (field : HeaderField) (a b count rev out : Bits) :
    step (cfg (.read field) [] a b count rev out) =
      some (cfg (afterHeader field) [] a b count
        (if field = .parameter ∨ field = .advice then false :: rev else rev) out) := by
  cases field <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem start_block (side : Bool) (input activeWidth inactiveWidth count rev : Bits) :
    step (bankCfg (.next side) side input activeWidth inactiveWidth (true :: count) rev) =
      some (bankCfg (.block side) side input activeWidth inactiveWidth count rev) := by
  cases side <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem emit_block_bit (side : Bool) (input live spare count rev : Bits) :
    step (bankCfg (.block side) side input (true :: live) spare count rev) =
      some (bankCfg (.block side) side input.tail live (true :: spare) count (input.headD false :: true :: rev)) := by
  cases side <;> cases input with
  | nil => (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
  | cons b xs => cases b <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem end_block (side : Bool) (input spare count rev : Bits) :
    step (bankCfg (.block side) side input [] spare count rev) =
      some (bankCfg (.next !side) (!side) input spare [] count (false :: rev)) := by
  cases side <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def unary : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => let q := unary xs; (q.1 + 1, q.2)

private theorem unary_size (x : Bits) : (unary x).1 + (unary x).2.length ≤ x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [unary]
    omega

private theorem unary_field (t : ℕ) (x : Bits) :
    unary (List.replicate t true ++ false :: x) = (t, x) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, unary, ih]

private theorem move_true (n : ℕ) (tail : Bits) :
    List.replicate n true ++ true :: tail = true :: (List.replicate n true ++ tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private def readWidthRun (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read .width) xs a b count rev out)
      (cfg (.read .count) q.2 (List.replicate q.1 true ++ a) b count rev out) (q.1+1) := by
  induction xs generalizing a with
  | nil => exact one (finish_missing_header .width a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => exact one (finish_header .width xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (read_width xs a b count rev out)) (ih (true :: a))

private def readCountRun (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read .count) xs a b count rev out)
      (cfg (.read .parameter) q.2 a b (List.replicate q.1 true ++ count) rev out) (q.1+1) := by
  induction xs generalizing count with
  | nil => exact one (finish_missing_header .count a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => exact one (finish_header .count xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (read_count xs a b count rev out)) (ih (true :: count))

private def copyHeaderRun (field : HeaderField) (hf : field = .parameter ∨ field = .advice)
    (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read field) xs a b count rev out)
      (cfg (afterHeader field) q.2 a b count (false :: (List.replicate q.1 true ++ rev)) out) (q.1+1) := by
  induction xs generalizing rev with
  | nil => simpa [unary, hf] using one (finish_missing_header field a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => simpa [unary, hf] using one (finish_header field xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (copy_header field hf xs a b count rev out)) (ih (true :: rev))

/-- Take exactly `width` bits, supplying zeroes when a malformed input ends early. -/
private def readBlock : ℕ → Bits → Bits × Bits
  | 0, xs => ([], xs)
  | n + 1, xs =>
    let remaining := readBlock n xs.tail
    (xs.headD false :: remaining.1, remaining.2)

private theorem readBlock_length (n : ℕ) (xs : Bits) : (readBlock n xs).1.length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [readBlock, ih]

private theorem readBlock_rest_length (n : ℕ) (xs : Bits) : (readBlock n xs).2.length ≤ xs.length := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    exact (ih xs.tail).trans (by cases xs <;> simp)

private theorem readBlock_append (xs tail : Bits) :
    readBlock xs.length (xs ++ tail) = (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [readBlock, ih]

private def blockRun (side : Bool) (n : ℕ) (xs spare count rev : Bits) :
    let q := readBlock n xs
    Run (bankCfg (.block side) side xs (List.replicate n true) spare count rev)
      (bankCfg (.next !side) (!side) q.2 (List.replicate n true ++ spare) [] count
        (false :: (quoteBits q.1).reverse ++ rev)) (n+1) := by
  induction n generalizing xs spare rev with
  | zero => exact one (end_block side xs spare count rev)
  | succ n ih =>
    simpa [readBlock, quoteBits, List.flatMap_cons, List.reverse_append, List.replicate_succ,
      move_true, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one (emit_block_bit side xs (List.replicate n true) spare count rev))
        (ih xs.tail (true :: spare) (xs.headD false :: true :: rev))

private def drainInput (xs a b acc : Bits) :
    Run (cfg .clearInput xs a b [] acc []) (cfg .clearA [] a b [] acc []) (xs.length+1) := by
  induction xs with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearInput (bit::xs) a b [] acc []) =
        some (cfg .clearInput xs a b [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def drainA (a b acc : Bits) :
    Run (cfg .clearA [] a b [] acc []) (cfg .clearB [] [] b [] acc []) (a.length+1) := by
  induction a with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearA [] (bit::xs) b [] acc []) =
        some (cfg .clearA [] xs b [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def drainB (b acc : Bits) :
    Run (cfg .clearB [] [] b [] acc []) (cfg .reverseOutput [] [] [] [] acc []) (b.length+1) := by
  induction b with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearB [] [] (bit::xs) [] acc []) =
        some (cfg .clearB [] [] xs [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def finalize (acc out : Bits) :
    Run (cfg .reverseOutput [] [] [] [] acc out) (done (acc.reverse ++ out)) (acc.length+1) := by
  induction acc generalizing out with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .reverseOutput [] [] [] [] (bit::xs) out) =
        some (cfg .reverseOutput [] [] [] [] xs (bit::out)) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (bit::out))

private def noMoreBlocks (side : Bool) (n : ℕ) (xs acc : Bits) :
    Run (bankCfg (.next side) side xs (List.replicate n true) [] [] acc)
      (done acc.reverse) (xs.length + n + acc.length + 5) := by
  cases side with
  | false =>
    let w := List.replicate n true
    have h : step (cfg (.next false) xs w [] [] acc []) =
        some (cfg .clearInput xs w [] [] acc []) := by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [bankCfg, w, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (seq (seq (seq (one h) (drainInput xs w [] acc)) (drainA w [] acc))
        (drainB [] acc)) (finalize acc [])
  | true =>
    let w := List.replicate n true
    have h : step (cfg (.next true) xs [] w [] acc []) =
        some (cfg .clearInput xs [] w [] acc []) := by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [bankCfg, w, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (seq (seq (seq (one h) (drainInput xs [] w acc)) (drainA [] w acc))
        (drainB w acc)) (finalize acc [])

private def blocks (width : ℕ) : ℕ → Bits → List Bits
  | 0, _ => []
  | count + 1, xs =>
    let q := readBlock width xs
    q.1 :: blocks width count q.2

private theorem blocks_flatten (width : ℕ) (ws : List Bits)
    (h : ∀ x ∈ ws, x.length = width) :
    blocks width ws.length ws.flatten = ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hRead := readBlock_append x xs.flatten
    rw [hx] at hRead
    simp [blocks, hRead, ht]

private theorem quote_length (w : Bits) : (quoteBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    simp [quoteBits, Nat.mul_succ, Nat.add_comm]
    omega

private def blocksRun (side : Bool) (width count : ℕ) (xs acc : Bits) :
    Run (bankCfg (.next side) side xs (List.replicate width true) []
        (List.replicate count true) acc)
      (done (acc.reverse ++ encodeWords (blocks width count xs)))
      (count * (3*width+3) + xs.length + width + acc.length + 5) := by
  induction count generalizing side xs acc with
  | zero => simpa [blocks, encodeWords] using noMoreBlocks side width xs acc
  | succ count ih =>
    let q := readBlock width xs
    let acc' := false :: (quoteBits q.1).reverse ++ acc
    let counter := List.replicate count true
    have first := one (start_block side xs (List.replicate width true) [] counter acc)
    have middle : Run (bankCfg (.block side) side xs (List.replicate width true) [] counter acc)
        (bankCfg (.next !side) (!side) q.2 (List.replicate width true) [] counter acc') (width+1) := by
      simpa only [List.append_nil] using blockRun side width xs [] counter acc
    have hSize : acc'.length = acc.length + 2*width + 1 := by
      simp [acc', q, quote_length, readBlock_length, Nat.add_comm]
    have hOut : acc'.reverse = acc.reverse ++ quoteBits q.1 ++ [false] := by
      simp [acc', List.reverse_cons, List.reverse_append]
    have hRest : q.2.length ≤ xs.length := readBlock_rest_length width xs
    have hb :
        (1 + (width + 1)) + (count * (3*width+3) + q.2.length + width + acc'.length + 5) ≤
          (count+1) * (3*width+3) + xs.length + width + acc.length + 5 := by
      rw [Nat.add_mul, Nat.one_mul, hSize]
      omega
    simpa [blocks, encodeWords, counter, q, hOut, List.append_assoc, List.replicate_succ] using
      relax (seq (seq first middle) (ih (!side) q.2 acc')) hb


/-- Frame a fixed number of fixed-width seed words. The first two unary fields
give the width and count, and the next two are passed to the batch evaluator. -/
def format : Bits → Bits := fun w =>
  let t := unary w
  let k := unary t.2
  let n := unary k.2
  let a := unary n.2
  encAdvice n.1 a.1 (encodeWords (blocks t.1 k.1 a.2))

private def time : Polynomial ℕ :=
  ((Polynomial.X : Polynomial ℕ) + 1) * (Polynomial.C 3 * Polynomial.X + Polynomial.C 12)

set_option maxHeartbeats 1500000 in
private def formatRun (w : Bits) :
    Run (cfg (.read .width) w [] [] [] [] []) (done (format w)) (time.eval w.length) := by
  let T := unary w
  let K := unary T.2
  let N := unary K.2
  let A := unary N.2
  let revN := false :: List.replicate N.1 true
  let revA := false :: (List.replicate A.1 true ++ revN)
  have r₁ : Run (cfg (.read .width) w [] [] [] [] [])
      (cfg (.read .count) T.2 (List.replicate T.1 true) [] [] [] []) (T.1+1) := by
    simpa only [List.append_nil] using readWidthRun w [] [] [] [] []
  have r₂ : Run (cfg (.read .count) T.2 (List.replicate T.1 true) [] [] [] [])
      (cfg (.read .parameter) K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] [])
      (K.1+1) := by
    simpa only [List.append_nil] using readCountRun T.2 (List.replicate T.1 true) [] [] [] []
  have r₃ : Run (cfg (.read .parameter) K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] [])
      (cfg (.read .advice) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN [])
      (N.1+1) := by
    simpa only [afterHeader, N, revN, List.append_nil] using copyHeaderRun .parameter (Or.inl rfl)
      K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] []
  have r₄ : Run (cfg (.read .advice) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN [])
      (bankCfg (.next false) false A.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revA)
      (A.1+1) :=
    copyHeaderRun .advice (Or.inr rfl) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN []
  have hAppend (out : Bits) : revA.reverse ++ out = encAdvice N.1 A.1 out := by
    simp [encAdvice, enc, revA, revN, List.reverse_cons, List.reverse_append, List.append_assoc]
  have r₅ : Run (bankCfg (.next false) false A.2 (List.replicate T.1 true) []
        (List.replicate K.1 true) revA)
      (done (format w)) (K.1*(3*T.1+3) + A.2.length + T.1 + revA.length + 5) := by
    simpa only [format, T, K, N, A, hAppend] using blocksRun false T.1 K.1 A.2 revA
  have hT : T.1 + T.2.length ≤ w.length := unary_size w
  have hK : K.1 + K.2.length ≤ T.2.length := unary_size T.2
  have hN : N.1 + N.2.length ≤ K.2.length := unary_size K.2
  have hA : A.1 + A.2.length ≤ N.2.length := unary_size N.2
  have hLen : revA.length = N.1 + A.1 + 2 := by
    simp [revA, revN, Nat.add_comm]
    omega
  have hProd : K.1*(3*T.1+3) ≤ w.length*(3*w.length+3) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine relax (seq (seq (seq (seq r₁ r₂) r₃) r₄) r₅) ?_
  simp only [time, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C]
  calc
    _ ≤ w.length * (3*w.length+3) + 4*w.length + 11 := by omega
    _ ≤ _ := by nlinarith

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) : initList machine w = cfg (.read .width) w [] [] [] [] [] := by
  refine cfg_eq (c := initList machine w) (d := cfg (.read .width) w [] [] [] [] []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk]

theorem format_polytime : PolyTimeComputable format := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((format w).map id))
    (time.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq] using formatRun w

theorem format_encAdvice (t n a : ℕ) (ws : List Bits)
    (hLen : ∀ w ∈ ws, w.length = t) :
    format (encAdvice t ws.length (encAdvice n a ws.flatten)) =
      encAdvice n a (encodeWords ws) := by
  simp only [format, encAdvice, enc, unary_field]
  rw [blocks_flatten t ws hLen]

/-- A single-block request keeps the requested prefix and drops the surplus bits. -/
theorem format_prefix (t n a : ℕ) (w : Bits) (h : t ≤ w.length) :
    format (encAdvice t 1 (encAdvice n a w)) =
      encAdvice n a (encodeWords [w.take t]) := by
  simp only [format, encAdvice, enc, unary_field, blocks]
  have ht : (w.take t).length = t := by simp [List.length_take, Nat.min_eq_left h]
  have hRead := readBlock_append (w.take t) (w.drop t)
  rw [ht, List.take_append_drop] at hRead
  rw [hRead]

end

end HILL.PRG.BlockFormatter

end HILL416_BlockFormatter

namespace HILL.PRG

open WordCodecs CLRS.Chapter34.Turing.PolyBuilder

private def constantWordSpec (xs : Bits) : StatefulFlatMapSpec Unit Bool Bool where
  initial := ()
  action _ _ := ([], ())
  finish _ := xs

private theorem constantWord_apply (xs w : Bits) :
    rewriteStatefulFlatMap (constantWordSpec xs) w = xs := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem polytime_constWord (xs : Bits) : PolyTimeComputable (fun _ : Bits => xs) :=
  (funext (constantWord_apply xs)) ▸ ⟨statefulFlatMap_computableInPolyTime (constantWordSpec xs)⟩

theorem polytime_idWord : PolyTimeComputable (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime id⟩

/-- Remove one terminated unary field. -/
def dropUnary (w : Bits) : Bits := splitAdviceHeader false (false :: w)

theorem dropUnary_polytime : PolyTimeComputable dropUnary :=
  polytime_comp (polytime_append (polytime_constWord [false]) polytime_idWord)
    (splitAdviceHeader_polytime false)

theorem dropUnary_replicate (p : ℕ) (w : Bits) :
    dropUnary (List.replicate p true ++ false :: w) = w :=
  splitAdviceHeader_encAdvice false 0 p w

theorem dropUnary_encAdvice (n a : ℕ) (w : Bits) :
    dropUnary (encAdvice n a w) = List.replicate a true ++ false :: w :=
  dropUnary_replicate n (List.replicate a true ++ false :: w)

/-- Keep the requested number of bits of the payload, with the width in the first field. -/
def takeUnary (w : Bits) : Bits :=
  unquoteWords (splitAdviceHeader false
    (BlockFormatter.format (unaryParameter w ++ [false, true, false, false, false] ++ dropUnary w)))

theorem takeUnary_polytime : PolyTimeComputable takeUnary :=
  polytime_comp (polytime_comp (polytime_comp
    (polytime_append (polytime_append unaryParameter_polytime
      (polytime_constWord [false, true, false, false, false])) dropUnary_polytime)
    BlockFormatter.format_polytime) (splitAdviceHeader_polytime false)) unquoteWords_polytime

theorem takeUnary_replicate (j : ℕ) (w : Bits) (h : j ≤ w.length) :
    takeUnary (List.replicate j true ++ false :: w) = w.take j := by
  simp only [takeUnary, unaryParameter_replicate, dropUnary_replicate]
  rw [show List.replicate j true ++ [false, true, false, false, false] ++ w =
    encAdvice j 1 (encAdvice 0 0 w) by simp [encAdvice, enc, List.append_assoc]]
  rw [BlockFormatter.format_prefix j 0 0 w h]
  simp only [splitAdviceHeader_encAdvice, Bool.false_eq_true, if_false,
    unquoteWords_encodeWords, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem isPoly_of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : IsPoly g) : IsPoly f := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, fun n => (h n).trans (hc n)⟩

/-- A fixed pair of bounded integers still fits in polynomially many unary symbols. -/
theorem isPoly_pair {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => Nat.pair (p n) (q n)) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  let d := max u v
  let a := (2*d+1)^2
  let e := max (max (2*d) a) (Nat.pair (p 0) (q 0))
  refine ⟨e, ?_⟩
  intro n
  by_cases hn : n = 0
  · rw [hn]
    exact (le_max_right _ _).trans (Nat.le_add_left _ _)
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hUD : u ≤ d := le_max_left _ _
  have hVD : v ≤ d := le_max_right _ _
  have hpD : p n ≤ d*n^d+d :=
    (hu n).trans (Nat.add_le_add (Nat.mul_le_mul hUD (Nat.pow_le_pow_right hn0 hUD)) hUD)
  have hqD : q n ≤ d*n^d+d :=
    (hv n).trans (Nat.add_le_add (Nat.mul_le_mul hVD (Nat.pow_le_pow_right hn0 hVD)) hVD)
  have hmax : max (p n) (q n) + 1 ≤ (2*d+1)*n^d := by
    calc
      _ ≤ (d*n^d+d) + 1 := Nat.add_le_add_right (max_le hpD hqD) 1
      _ ≤ d*n^d + (d+1)*n^d := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn0)) _
      _ = _ := by ring
  have ha : a ≤ e := (le_max_right _ _).trans (le_max_left _ _)
  have he' : 2*d ≤ e := (le_max_left (2*d) a).trans (le_max_left _ _)
  have he : d*2 ≤ e := by simpa only [Nat.mul_comm d 2] using he'
  calc
    _ ≤ (max (p n) (q n) + 1)^2 := (Nat.pair_lt_max_add_one_sq _ _).le
    _ ≤ ((2*d+1)*n^d)^2 := Nat.pow_le_pow_left hmax _
    _ = a * n^(d*2) := by rw [mul_pow, ← pow_mul]
    _ ≤ e*n^e := Nat.mul_le_mul ha (Nat.pow_le_pow_right hn0 he)
    _ ≤ _ := Nat.le_add_right _ _
theorem uniformProb_eq_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (e : α → Prop) [DecidablePred e] :
    uniformProb S e = (∑ x ∈ S, if e x then (1 : ℝ) else 0) / S.card := by
  simp [uniformProb]

theorem uniformProb_product_average {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (e : α → β → Prop) [∀ x, DecidablePred (e x)] :
    uniformProb (S ×ˢ T) (fun p => e p.1 p.2) =
      (∑ x ∈ S, uniformProb T (e x)) / S.card := by
  simp only [uniformProb_eq_sum, Finset.sum_product, Finset.card_product, Nat.cast_mul,
    Finset.sum_div, div_div, mul_comm]

theorem idPTimeParam : PTimeParam id := by
  refine ⟨⟨1, by decide, ?_⟩, ?_⟩
  · intro n hn
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    simp only [id_eq, Nat.cast_one, pow_one, one_mul]
    exact ⟨(div_le_one_of_le₀ hn' (zero_le_one.trans hn')).trans hn', le_rfl⟩
  · let body : LoopBody Bool Bool := ⟨fun _ => [true], fun _ => 1, fun _ => by simp⟩
    have he (w : Bits) : w.flatMap body.emit = List.replicate w.length true := by
      induction w with
      | nil => rfl
      | cons b w ih =>
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (true :: ·) ih
    exact (funext he) ▸ (show PolyTimeComputable (fun w : Bits => w.flatMap body.emit) from
      ⟨boundedLoop_computableInPolyTime body⟩)
theorem ptimeParamIsPoly : ∀ k, PTimeParam k → IsPoly k := by
  intro k hk
  obtain ⟨c, _, hc⟩ := hk.1
  let d := max (k 0) c
  refine ⟨d, fun n => ?_⟩
  by_cases hn : n = 0
  · rw [hn]
    exact (le_max_left _ _).trans (Nat.le_add_left _ _)
  · have hn' : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hu : k n ≤ c*n^c := by
      apply Nat.cast_le (α := ℝ) |>.mp
      simpa only [Nat.cast_mul, Nat.cast_pow] using (hc n hn').2
    exact hu.trans ((Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hn'
      (le_max_right _ _))).trans (Nat.le_add_right _ _))
end HILL.PRG
open HILL.PRG
namespace HILL.PRG.Leakage
open WordCodecs UnpairMachine HybridTape CLRS.Chapter34.Turing.PolyBuilder
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/- The inverse machine needs two cuts and two padding lengths. Recover them
   from the length of the payload, using the model's freedom to choose the
   polynomially bounded length of the random tape. -/
open scoped BigOperators

theorem cube_card (T : ℕ) : (cube T).card = 2 ^ T := by
  unfold cube Levin2003.cube
  rw [Finset.card_image_of_injective _ List.ofFn_injective]
  simp

private def zerosSpec : StatefulFlatMapSpec Unit Bool Bool where
  initial := ()
  action _ _ := ([false], ())
  finish _ := []

private theorem zerosSpec_apply (w : Bits) :
    rewriteStatefulFlatMap zerosSpec w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (false :: ·) ih

private theorem zeros_polytime :
    PolyTimeComputable (fun w : Bits => List.replicate w.length false) :=
  (funext zerosSpec_apply) ▸ ⟨statefulFlatMap_computableInPolyTime zerosSpec⟩

def front (w : Bits) := unaryParameter (decodeWord w)
def back (w : Bits) := unaryParameter (dropUnary (decodeWord w))

theorem front_pt : PolyTimeComputable front :=
  polytime_comp decodeWord_polytime unaryParameter_polytime

theorem back_pt : PolyTimeComputable back := by
  have h := polytime_comp (polytime_comp decodeWord_polytime dropUnary_polytime) unaryParameter_polytime
  exact h

theorem front_eq (w : Bits) (p q : ℕ) (hw : w.length = Nat.pair p q) :
    front w = List.replicate p true := by
  simp only [front, decodeWord_of_length_pair w p q hw, unaryParameter_encAdvice]

theorem back_eq (w : Bits) (p q : ℕ) (hw : w.length = Nat.pair p q) :
    back w = List.replicate q true := by
  simp only [back, decodeWord_of_length_pair w p q hw, dropUnary_encAdvice, unaryParameter_replicate]

def zeros (w : Bits) := List.replicate w.length false

def cut (l x : Bits) := takeUnary (l ++ false :: x)

theorem cut_pt {l x : Bits → Bits} (hl : PolyTimeComputable l) (hx : PolyTimeComputable x) :
    PolyTimeComputable (fun w => cut (l w) (x w)) :=
  polytime_comp (polytime_append hl (polytime_append (polytime_constWord [false]) hx))
    takeUnary_polytime

def injectFields (w : Bits) :=
  let t := dropUnary w
  let d := back t
  let z := zeros (front (back d))
  (unaryParameter w ++ [false]) ++ cut (front t) t ++ z ++ front d ++ z ++
    (cut (back (back d)) t.reverse).reverse

theorem injectFields_pt : PolyTimeComputable injectFields := by
  have hr : PolyTimeComputable (List.reverse : Bits → Bits) :=
    ⟨reverse_computableInPolyTime (Γ := Bool)⟩
  have ht := dropUnary_polytime
  have hd := polytime_comp ht back_pt
  have he := polytime_comp hd back_pt
  have hz := polytime_comp (polytime_comp he front_pt) zeros_polytime
  have H := polytime_append (polytime_append (polytime_append
    (polytime_append (polytime_append (polytime_append unaryParameter_polytime
      (polytime_constWord [false])) (cut_pt (polytime_comp ht front_pt) ht)) hz)
    (polytime_comp hd front_pt)) hz) (polytime_comp (cut_pt (polytime_comp he back_pt)
      (polytime_comp ht hr)) hr)
  unfold injectFields zeros
  simpa only [Function.comp_def] using H

def pack (p i b q : ℕ) := Nat.pair p (Nat.pair i (Nat.pair b q))

theorem injectFields_spec (n p i b q : ℕ) (P D Q : Bits)
    (hp : P.length = p) (hq : Q.length = q)
    (ht : (P ++ D ++ Q).length = pack p i b q) :
    injectFields (enc n (P ++ D ++ Q)) =
      enc n (P ++ List.replicate b false ++ List.replicate i true ++ List.replicate b false ++ Q) := by
  have h1 := back_eq _ _ _ ht
  have h2 := back_eq (List.replicate (Nat.pair i (Nat.pair b q)) true) i (Nat.pair b q)
    (List.length_replicate ..)
  have h3 := back_eq (List.replicate (Nat.pair b q) true) b q (List.length_replicate ..)
  have h4 := front_eq (List.replicate (Nat.pair i (Nat.pair b q)) true) i (Nat.pair b q)
    (List.length_replicate ..)
  have h5 := front_eq (List.replicate (Nat.pair b q) true) b q (List.length_replicate ..)
  have ht' : cut (List.replicate p true) (P ++ D ++ Q) = P := by
    rw [cut, takeUnary_replicate _ _ (by simp [hp]), ← hp, List.append_assoc, List.take_left]
  have hq' : (cut (List.replicate q true) (P ++ D ++ Q).reverse).reverse = Q := by
    rw [cut, takeUnary_replicate _ _ (by simp [hq]), List.reverse_append,
      ← hq, ← (show Q.reverse.length = Q.length from List.length_reverse), List.take_left, List.reverse_reverse]
  simp only [injectFields, enc, unaryParameter_replicate, dropUnary_replicate,
    front_eq _ _ _ ht, h1,h2,h3,h4,h5,ht',hq', zeros, List.length_replicate]
  simp [List.append_assoc]

theorem poly_add {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p n + q n) :=
  isPoly_of_le (fun _ => Nat.add_le_pair _ _) (isPoly_pair hp hq)

def width (n i : ℕ) := i + Nat.clog 2 (2*n)

def slack (F : FunEns) (h : HashFamily) (B : Adv) (n i : ℕ) :=
  let p := F.ℓ n + width n i
  let q := h.keyLen n + B.coins n
  pack p i (n-i) q - (p+q)

def budget (F : FunEns) (h : HashFamily) (B : Adv) (n i : ℕ) :=
  width n i + slack F h B n i + h.keyLen n + B.coins n

theorem size_spec (F : FunEns) (h : HashFamily) (B : Adv) (n i : ℕ) :
    F.ℓ n + budget F h B n i =
      pack (F.ℓ n + width n i) i (n-i) (h.keyLen n + B.coins n) := by
  let p := F.ℓ n + width n i
  let q := h.keyLen n + B.coins n
  have ha := Nat.add_le_pair p (Nat.pair i (Nat.pair (n-i) q))
  have hb := Nat.right_le_pair i (Nat.pair (n-i) q)
  have hc := Nat.right_le_pair (n-i) q
  unfold budget slack pack
  dsimp only [p,q] at *
  omega

theorem budget_poly (F : FunEns) (h : HashFamily) (B : Adv)
    (hF : F.PTime (fun _ => 0)) (hh : h.PTime)
    (j : ℕ → ℕ) (hj : ∀ n, j n ≤ n) :
    IsPoly (fun n => budget F h B n (j n)) := by
  have hid : IsPoly id := ptimeParamIsPoly id idPTimeParam
  have hi := isPoly_of_le hj hid
  have hc : IsPoly (fun n => Nat.clog 2 (2*n)) := by
    apply isPoly_of_le _ (poly_add hid hid)
    intro n
    change Nat.clog 2 (2*n) ≤ n+n
    rw [two_mul]
    exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hp := poly_add (ptimeParamIsPoly _ hF.2.1) (poly_add hi hc)
  have hq := poly_add hh.1 B.coinsPoly
  refine isPoly_of_le ?_ (isPoly_pair hp (isPoly_pair hi
    (isPoly_pair (isPoly_of_le (fun n => Nat.sub_le n (j n)) hid) hq)))
  intro n
  exact (Nat.le_add_left _ _).trans (size_spec F h B n (j n)).le

def inverter (F : FunEns) (h : HashFamily) (B : Adv)
    (hF : F.PTime (fun _ => 0)) (hh : h.PTime)
    (j : ℕ → ℕ) (hj : ∀ n, j n ≤ n) : Adv where
  run := B.run ∘ injectFields
  polyTime := polytime_comp injectFields_pt B.polyTime
  coins n := budget F h B n (j n)
  coinsPoly := budget_poly F h B hF hh j hj

abbrev Entry (n : ℕ) := (Bits × Fin n) × Bits
abbrev Row (n : ℕ) := Entry n × Bits

def tape (h : HashFamily) (n : ℕ) (e : Entry n) :=
  (h.eval n e.2 e.1.1).take (width n e.1.2.val)

def side (F : FunEns) (h : HashFamily) (n : ℕ) (e : Entry n) :=
  padTo (F.f 0 n e.1.1) (F.ℓ n) ++ padTo (tape h n e) (h.outLen n) ++ indexBits e.1.2 ++ e.2

def recovered (F : FunEns) (h : HashFamily) (B : Adv) (n : ℕ) :=
  ((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube (B.coins n)).filter
    (fun r => B.run (enc n (side F h n r.1 ++ r.2)) = r.1.1.1)

def slab (F : FunEns) (h : HashFamily) (B : Adv) (n : ℕ) (i : Fin n) :=
  (recovered F h B n).filter (fun r => r.1.1.2 = i)

def fiber (F : FunEns) (n : ℕ) (x : Bits) :=
  (cube n).filter (fun z => F.f 0 n z = F.f 0 n x)

theorem row_data {F : FunEns} {h : HashFamily} {B : Adv} {n : ℕ} {i : Fin n} {r : Row n}
    (hr : r ∈ slab F h B n i) :
    r.1.1.1 ∈ cube n ∧ i.val ≤ Nat.clog 2 (fiber F n r.1.1.1).card ∧
    r.1.2 ∈ cube (h.keyLen n) ∧ r.2 ∈ cube (B.coins n) ∧
    B.run (enc n (side F h n r.1 ++ r.2)) = r.1.1.1 ∧ r.1.1.2 = i := by
  simp only [slab,recovered,T64,Finset.mem_filter,Finset.mem_product] at hr
  obtain ⟨⟨⟨⟨⟨⟨hx,_⟩,hd⟩,hk⟩,hr⟩,he⟩,hi⟩ := hr
  subst i
  exact ⟨hx,hd,hk,hr,he,rfl⟩

theorem two_clog_bound {x : ℕ} (hx : 0 < x) : 2^(Nat.clog 2 x) ≤ 2*x := by
  by_cases h : 1 < x
  · have hs := Nat.clog_pos (b := 2) (by decide) h
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
    rw [Nat.pred_eq_sub_one] at hp
    rw [← Nat.sub_add_cancel hs, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 hp.le
  · have : x = 1 := by omega
    simp [this]

theorem width_bound {F : FunEns} {h : HashFamily} {B : Adv} {n : ℕ} {i : Fin n} {r : Row n}
    (hr : r ∈ slab F h B n i) :
    2^width n i.val ≤ 8*n*(fiber F n r.1.1.1).card := by
  obtain ⟨hx,hi,_⟩ := row_data hr
  have hf : 0 < (fiber F n r.1.1.1).card := Finset.card_pos.mpr
    ⟨_, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  rw [width,pow_add]
  exact (Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
    (two_clog_bound hf)) (two_clog_bound (by omega : 0 < 2*n))).trans (by ring_nf; exact le_rfl)
abbrev Ticket (n : ℕ) := Σ _ : Row n, Bits × Bits

def trials (F : FunEns) (h : HashFamily) (B : Adv) (n : ℕ) (i : Fin n) : Finset (Ticket n) :=
  (slab F h B n i).sigma (fun r => fiber F n r.1.1.1 ×ˢ cube (slack F h B n i.val))

def assignment (h : HashFamily) {n : ℕ} (t : Ticket n) : Bits × Bits :=
  (t.2.1, tape h n t.1.1 ++ t.2.2 ++ (t.1.1.2 ++ t.1.2))

theorem pad_full {w : Bits} {n : ℕ} (hw : w.length = n) : padTo w n = w := by
  subst n
  simp [padTo]

theorem tape_len {F : FunEns} {h : HashFamily} {B : Adv} {n : ℕ} {i : Fin n} {r : Row n}
    (hr : r ∈ slab F h B n i) (hh : h.PTime)
    (hin : h.inLen n = n) (hout : h.outLen n = n + Nat.clog 2 (2*n)) :
    (tape h n r.1).length = width n i.val := by
  obtain ⟨hx,_,hk,_,_,hi⟩ := row_data hr
  obtain ⟨M,_,he⟩ := hh.2.2.2.2
  have hl := (he n _ _ hk (show r.1.1.1 ∈ cube (h.inLen n) by rw [hin]; exact hx)).2
  rw [tape, hi, List.length_take, hl, hout, width, Nat.min_eq_left (by omega)]

theorem pad_short {w : Bits} {n b : ℕ} (hw : n = w.length + b) :
    padTo w n = w ++ List.replicate b false := by
  have hle : w.length ≤ n := by omega
  rw [padTo, List.take_of_length_le hle, show n - w.length = b by omega]

theorem index_eq {n : ℕ} (i : Fin n) :
    indexBits i = List.replicate i.val true ++ List.replicate (n-i.val) false := by
  unfold indexBits
  rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
  congr 2
  omega

def execute (F : FunEns) (B : Adv) (n : ℕ) (u : Bits × Bits) : Bits :=
  B.run (injectFields (enc n (F.f 0 n u.1 ++ u.2)))

theorem replay {F : FunEns} {h : HashFamily} {B : Adv} {n : ℕ} {i : Fin n}
    (hf : ∀ n, F.t n = n) (hF : F.PTime (fun _ => 0)) (hh : h.PTime)
    (hin : h.inLen n = n) (hout : h.outLen n = n + Nat.clog 2 (2*n))
    {t : Ticket n} (ht : t ∈ trials F h B n i) :
    execute F B n (assignment h t) = t.1.1.1.1 ∧
    (assignment h t).2.length = budget F h B n i.val := by
  rcases t with ⟨r,z,d⟩
  obtain ⟨hr,hd'⟩ := Finset.mem_sigma.mp ht
  obtain ⟨hz,hd⟩ := Finset.mem_product.mp hd'
  obtain ⟨_,hz⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx,_,hk,hb,he,hi⟩ := row_data hr
  obtain ⟨M,_,hM⟩ := hF.2.2.2
  have hl := (hM n _ (show r.1.1.1 ∈ cube (F.t n) by rw [hf]; exact hx)).2
  have htape := tape_len hr hh hin hout
  have hklen := (mem_cube_length _ _).mp hk
  have hblen := (mem_cube_length _ _).mp hb
  have hdlen := (mem_cube_length _ _).mp hd
  have htotal : (tape h n r.1 ++ d ++ (r.1.2 ++ r.2)).length = budget F h B n i.val := by
    simp only [List.length_append, htape, hklen, hblen, hdlen, budget, add_assoc]
  refine ⟨?_, htotal⟩
  have henc := injectFields_spec n (F.ℓ n + width n i.val) i.val (n-i.val)
    (h.keyLen n + B.coins n) (F.f 0 n r.1.1.1 ++ tape h n r.1) d (r.1.2 ++ r.2)
    (by simp only [List.length_append, hl,htape]) (by simp only [List.length_append,hklen,hblen])
    (by rw [List.append_assoc _ d, List.append_assoc, List.length_append, hl, ← List.append_assoc,
      htotal, size_spec])
  have hp : padTo (tape h n r.1) (h.outLen n) = tape h n r.1 ++ List.replicate (n-i.val) false :=
    pad_short (by rw [htape,hout,width]; omega)
  change B.run (injectFields (enc n (F.f 0 n z ++ (tape h n r.1 ++ d ++ (r.1.2 ++ r.2))))) = _
  simp only [List.append_assoc] at henc ⊢
  rw [hz,henc]
  unfold side at he
  rw [hi] at he
  simpa only [pad_full hl,hp,index_eq,List.append_assoc] using he


def hit (F : FunEns) (A : Adv) (n : ℕ) :=
  (cube (F.t n) ×ˢ cube (A.coins n)).filter
    (fun z => let out := A.run (enc n (F.f 0 n z.1 ++ z.2))
              out ∈ cube (F.t n) ∧ F.f 0 n out = F.f 0 n z.1)

theorem assignment_inj {F : FunEns} {h : HashFamily} {B : Adv} {n : ℕ} {i : Fin n}
    (hf : ∀ n, F.t n = n) (hF : F.PTime (fun _ => 0)) (hh : h.PTime)
    (hin : h.inLen n = n) (hout : h.outLen n = n + Nat.clog 2 (2*n)) :
    Set.InjOn (assignment h) (↑(trials F h B n i) : Set (Ticket n)) := by
  rintro ⟨r,z,d⟩ hr ⟨s,u,e⟩ hs heq
  have he := congrArg (execute F B n) heq
  rw [(replay hf hF hh hin hout hr).1, (replay hf hF hh hin hout hs).1] at he
  obtain ⟨hr',hd⟩ := Finset.mem_sigma.mp hr
  obtain ⟨hs',he'⟩ := Finset.mem_sigma.mp hs
  have hdr := (mem_cube_length _ _).mp (Finset.mem_product.mp hd).2
  have hes := (mem_cube_length _ _).mp (Finset.mem_product.mp he').2
  have htr := tape_len hr' hh hin hout
  have hts := tape_len hs' hh hin hout
  obtain ⟨_,_,hkr,_,_,hir⟩ := row_data hr'
  obtain ⟨_,_,hks,_,_,his⟩ := row_data hs'
  have hz : z = u := congrArg Prod.fst heq
  have hu : tape h n r.1 ++ d ++ (r.1.2 ++ r.2) = tape h n s.1 ++ e ++ (s.1.2 ++ s.2) :=
    congrArg Prod.snd heq
  obtain ⟨hl,ht⟩ := List.append_inj hu (by rw [List.length_append, List.length_append,htr,hts,hdr,hes])
  have hde := (List.append_inj hl (htr.trans hts.symm)).2
  obtain ⟨hk,hb⟩ := List.append_inj ht
    (((mem_cube_length _ _).mp hkr).trans ((mem_cube_length _ _).mp hks).symm)
  have hrs : r = s := Prod.ext (Prod.ext (Prod.ext he (hir.trans his.symm)) hk) hb
  subst s u e
  rfl

theorem tickets_le {F : FunEns} {h : HashFamily} {B : Adv} {n : ℕ} {i : Fin n}
    (hf : ∀ n, F.t n = n) (hF : F.PTime (fun _ => 0)) (hh : h.PTime)
    (hin : h.inLen n = n) (hout : h.outLen n = n + Nat.clog 2 (2*n))
    (j : ℕ → ℕ) (hj : ∀ n, j n ≤ n) (hi : j n = i.val) :
    (trials F h B n i).card ≤ (hit F (inverter F h B hF hh j hj) n).card := by
  refine Finset.card_le_card_of_injOn (assignment h) ?_ (assignment_inj hf hF hh hin hout)
  intro t ht
  obtain ⟨hout',hsize⟩ := replay hf hF hh hin hout ht
  obtain ⟨hr,hd⟩ := Finset.mem_sigma.mp ht
  obtain ⟨hx,hz⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hd).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
  · rw [hf]
    exact hx
  · rw [mem_cube_length]
    change _ = budget F h B n (j n)
    rw [hi]
    exact hsize
  · change execute F B n (assignment h t) ∈ cube (F.t n) ∧
      F.f 0 n (execute F B n (assignment h t)) = F.f 0 n t.2.1
    rw [hout',hf]
    exact ⟨(row_data hr).1,hz.symm⟩

theorem tickets_ge (F : FunEns) (h : HashFamily) (B : Adv) (n : ℕ) (i : Fin n) :
    (slab F h B n i).card * 2^width n i.val * 2^slack F h B n i.val ≤
      8*n * (trials F h B n i).card := by
  rw [trials,Finset.card_sigma,Finset.mul_sum, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.card_product, cube_card, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (width_bound hr)

theorem exists_index (F : FunEns) (h : HashFamily) (B : Adv) (n : ℕ) (hn : 1 ≤ n) :
    ∃ i : Fin n, (recovered F h B n).card ≤ n * (slab F h B n i).card := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n =>
    (slab F h B n i).card) ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  have hl : (∑ j : Fin n, (slab F h B n j).card) = (recovered F h B n).card := by
    unfold slab
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  rw [← hl]
  exact (Finset.sum_le_sum hi).trans (by simp)

theorem T_lower (F : FunEns) (n : ℕ) (hn : 1 ≤ n) : (cube n).card ≤ (T64 F n).card := by
  refine Finset.card_le_card_of_injOn (fun x => (x,⟨0,hn⟩)) ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,Nat.zero_le _⟩
  · exact (fun _ _ _ _ he => congrArg Prod.fst he)

theorem probability_bound {a b c d e r K : ℕ} (h : a * e ≤ r * b * K)
    (hd : 0 < d) (hd' : d ≤ c) (he : 0 < e) (hk : 0 < K) :
    (a : ℝ) / ((c : ℝ)*K) ≤ (r : ℝ) * ((b : ℝ) / (d*e : ℝ)) := by
  have hc : 0 < c := hd.trans_le hd'
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have H : a * (d*e) ≤ r*b*(c*K) := by
    calc
      _ = a * e * d := by ring
      _ ≤ r * b * K * c := Nat.mul_le_mul h hd'
      _ = _ := by ring
  exact_mod_cast H

theorem ratio {F : FunEns} {h : HashFamily} {B : Adv} {n : ℕ} {i : Fin n}
    (hf : ∀ n, F.t n = n) (hF : F.PTime (fun _ => 0)) (hh : h.PTime)
    (hin : h.inLen n = n) (hout : h.outLen n = n + Nat.clog 2 (2*n))
    (j : ℕ → ℕ) (hj : ∀ n, j n ≤ n) (hi : j n = i.val)
    (hm : (recovered F h B n).card ≤ n * (slab F h B n i).card) :
    uniformProb ((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube (B.coins n))
      (fun r => B.run (enc n (side F h n r.1 ++ r.2)) = r.1.1.1)
       ≤ ((8*n*n : ℕ) : ℝ) * invSucc F (inverter F h B hF hh j hj) n := by
  let A := inverter F h B hF hh j hj
  let K := 2 ^ h.keyLen n * 2 ^ B.coins n
  have hmid := (tickets_ge F h B n i).trans (Nat.mul_le_mul_left _ (tickets_le hf hF hh hin hout j hj hi))
  have hg : (recovered F h B n).card * 2^A.coins n ≤
      8*n*n * (hit F A n).card * K := by
    have hlen : A.coins n = budget F h B n i.val := by simp [A,inverter,hi]
    rw [hlen,budget,pow_add,pow_add,pow_add]
    calc
      _ = (recovered F h B n).card * 2^width n i.val * 2^slack F h B n i.val * K := by dsimp [K]; ring
      _ ≤ n * (8*n * (hit F A n).card) * K := by
        apply Nat.mul_le_mul_right
        exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm))).trans
          (by rw [mul_assoc n, mul_assoc n]; exact Nat.mul_le_mul_left _ hmid)
      _ = _ := by ring
  change ((recovered F h B n).card : ℝ) /
    (((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube (B.coins n)).card : ℝ) ≤
    ((8*n*n : ℕ) : ℝ) * ((hit F A n).card / (((cube (F.t n) ×ˢ cube (A.coins n)).card : ℝ)))
  simp only [Finset.card_product,cube_card,hf,Nat.mul_assoc,Nat.cast_mul]
  have hT := T_lower F n (by omega)
  rw [cube_card] at hT
  simpa only [K,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using
    probability_bound hg (by positivity : 0 < 2^n) hT (by positivity : 0 < 2^A.coins n)
      (by dsimp [K]; positivity)

theorem negligibleNatMul : ∀ (q : ℕ → ℕ) (u : ℕ → ℝ), IsPoly q → Negligible u → Negligible (fun n => (q n : ℝ) * u n) := by
  intro q u hq hu j
  obtain ⟨c, hc⟩ := hq
  obtain ⟨N, hN⟩ := hu (j+c+1)
  refine ⟨max N (2*c+1), ?_⟩
  intro n hn
  have hN' : N ≤ n := (le_max_left _ _).trans hn
  have hn' : 2*c+1 ≤ n := (le_max_right _ _).trans hn
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega : 1 ≤ n)
  have hp : 0 < (n : ℝ) ^ j := pow_pos (by linarith) _
  have hqpow : (q n : ℝ) ≤ (n : ℝ) ^ (c+1) := by
    calc
      _ ≤ (c : ℝ) * (n : ℝ)^c + c := by exact_mod_cast hc n
      _ ≤ (c : ℝ) * (n : ℝ)^c + (c : ℝ) * (n : ℝ)^c :=
        add_le_add_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hnR)) _
      _ = (2 * (c : ℝ)) * (n : ℝ)^c := by ring
      _ ≤ (n : ℝ) * (n : ℝ)^c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2*c ≤ n by omega)) (by positivity)
      _ = _ := by rw [pow_succ, mul_comm]
  change (q n : ℝ) * u n < 1 / (n : ℝ)^j
  by_cases h0 : q n = 0
  · rw [h0, Nat.cast_zero, zero_mul]
    exact one_div_pos.mpr hp
  have hlt := mul_lt_mul_of_pos_left (hN n hN') (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0) : (0:ℝ) < q n)
  refine hlt.trans_le ((mul_le_mul_of_nonneg_right hqpow (by positivity)).trans_eq ?_)
  have hDen : (n : ℝ)^(j+c+1) = (n : ℝ)^j * (n : ℝ)^(c+1) := by
    exact (congrArg (fun i : ℕ => (n : ℝ)^i) (by omega : j+c+1 = j+(c+1))).trans (pow_add _ _ _)
  rw [hDen, mul_one_div]
  simpa only [one_mul] using
    mul_div_mul_right (1 : ℝ) ((n : ℝ)^j) (show (n : ℝ)^(c+1) ≠ 0 by positivity)
theorem poly_mul {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p n * q n) := by
  apply isPoly_of_le _ (isPoly_pair hp hq)
  intro n
  have h := Nat.max_sq_add_min_le_pair (p n) (q n)
  exact (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans
    (by rw [← sq]; omega)

theorem poly_const (c : ℕ) : IsPoly (fun _ => c) :=
  ⟨c, fun _ => Nat.le_add_left _ _⟩

theorem hard_recovery (F : FunEns) (h : HashFamily)
    (hf : ∀ n, F.t n = n) (hOWF : IsOWF F) (hh : h.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2*n))
    (B : Adv) :
    Negligible (fun n => uniformProb ((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube (B.coins n))
      (fun r => B.run (enc n (side F h n r.1 ++ r.2)) = r.1.1.1)) := by
  classical
  let j : ℕ → ℕ := fun n => if hn : 1 ≤ n then (exists_index F h B n hn).choose.val else 0
  have hj (n : ℕ) : j n ≤ n := by
    dsimp [j]
    split
    · exact (Fin.isLt _).le
    · exact Nat.zero_le _
  let A := inverter F h B hOWF.1 hh j hj
  have hid : IsPoly id := ptimeParamIsPoly id idPTimeParam
  have hg := negligibleNatMul (fun n => 8*n*n) (invSucc F A)
    (poly_mul (poly_mul (poly_const 8) hid) hid) (hOWF.2 A)
  intro d
  obtain ⟨N,hN⟩ := hg d
  refine ⟨max 1 N,fun n hn => ?_⟩
  have hn' : 1 ≤ n := le_of_max_le_left hn
  exact lt_of_le_of_lt
    (ratio hf hOWF.1 hh (hin n hn') (hout n hn') j hj
      (by simp only [j,dif_pos hn']) (exists_index F h B n hn').choose_spec)
    (hN n (le_of_max_le_right hn))

theorem pad_length (w : Bits) (n : ℕ) : (padTo w n).length = n := by
  simp [padTo]

theorem index_length {n : ℕ} (i : Fin n) : (indexBits i).length = n := by
  rw [index_eq]
  simp only [List.length_append, List.length_replicate]
  omega

end HILL.PRG.Leakage

open HILL.PRG.Leakage HILL.PRG.HybridTape

theorem solution (F : FunEns) (hf : ∀ n, F.t n = n) (hOWF : IsOWF F)
    (h : HashFamily) (hh : h.IsUniversal)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (a : ℕ → ℕ) (ha : IsPoly a) :
    CompIndist a (fun n => F.ℓ n + h.outLen n + n + h.keyLen n + 1 + n)
      (fun n => lawOn ((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n)
        (fun z => padTo (F.f 0 n z.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.2 z.1.1.1).take (z.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.2 ++ z.1.2 ++ ip z.1.1.1 z.2 :: z.2))
      (fun n => lawOn (((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n) ×ˢ
          (Finset.univ : Finset Bool))
        (fun z => padTo (F.f 0 n z.1.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.1.2 z.1.1.1.1).take (z.1.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.1.2 ++ z.1.1.2 ++ z.2 :: z.1.2)) := by
  have hl : IsPoly F.ℓ := ptimeParamIsPoly _ hOWF.1.2.1
  have hid : IsPoly id := ptimeParamIsPoly _ idPTimeParam
  refine auxiliary_goldreich_levin (Ω := Entry)
    (fun n => T64 F n ×ˢ cube (h.keyLen n)) (fun _ e => e.1.1) (side F h)
    (fun n => F.ℓ n + h.outLen n + n + h.keyLen n)
    (poly_add (poly_add (poly_add hl hh.1.2.2.1) hid) hh.1.1) ?_ ?_
    (hard_recovery F h hf hOWF hh.1 hin hout) a ha
  · intro n hn
    exact (Finset.card_pos.mp ((Finset.card_pos.mpr (cube_nonempty n)).trans_le
      (T_lower F n hn))).product (cube_nonempty _)
  · intro n _ e he
    obtain ⟨hx,hk⟩ := Finset.mem_product.mp he
    refine ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1,?_⟩
    rw [mem_cube_length]
    simp only [side,List.length_append,pad_length,index_length,(mem_cube_length _ _).mp hk]
