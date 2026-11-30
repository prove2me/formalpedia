-- Prove2me | solution 1 for BddExp3SUM.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-29T12:53:16.0006+00:00
-- url     : https://prove2.me/submissions/b195dae3-eb47-4339-b201-99c96bc0bac5

import Definitions.hex_3e.hex_3e.Def_APSPSource_PaperStatements
import Definitions.hex_a1.hex_6e.Def_APSPSource_RemainingDefinitions
import Definitions.hex_e9.hex_bf.Def_APSPSource_ThreeSumApsp_Lang_Compiler_Cells
import Definitions.hex_06.hex_87.Def_APSPSource_ThreeSumApsp_Lang_Compiler_StatementCode
import Definitions.hex_0f.hex_0f.Def_APSPSource_ThreeSumApsp_Lang_Logic
import Definitions.hex_63.hex_d0.Def_APSPSource_ThreeSumApsp_Lang_Regions
import Definitions.hex_c7.hex_e5.Def_APSPSource_ThreeSumApsp_Lang_Syntax
import Definitions.hex_63.hex_c3.Def_APSPSource_ThreeSumApsp_Lang_WordSize
import Definitions.hex_f9.hex_b8.Def_APSPSource_ThreeSumApsp_Machine_Realized
import Definitions.hex_84.hex_66.Def_APSPSource_ThreeSumApsp_Machine_Solving
import Definitions.hex_e8.hex_df.Def_APSPSource_ThreeSumApsp_Machine_Steps
import Definitions.hex_a3.hex_9a.Def_APSPSource_ThreeSumApsp_Util_List
import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Notation
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Function
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Theorems.hex_3a.hex_4a.Thm_Light_Exec_bounded
import Theorems.hex_ac.hex_85.Thm_Light_Exec_mem_outside
import Theorems.hex_33.hex_25.Thm_Light_polyBound_le
import Theorems.hex_22.hex_f7.Thm_Light_Filter_allInstancesF_programF
import Definitions.hex_0b.hex_a0.Def_BddExp3SUM_ThinProduct
import Definitions.hex_60.hex_bc.Def_APSP2996001_Defs2
import Theorems.hex_c9.hex_15.Thm_ThreeSumApsp_Spec_length_nineStrs
import Theorems.hex_d4.hex_f5.Thm_ThreeSumApsp_Spec_mem_nineStrs
import Theorems.hex_66.hex_a6.Thm_ThreeSumApsp_Spec_pairwise_lt_nineStrs
import Theorems.hex_fc.hex_6b.Thm_ThreeSumApsp_eq_lowest_of_lt

/-! ===== BX_Compiler ===== -/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace EndStatement
end EndStatement
namespace ThreeSumApsp
end ThreeSumApsp
namespace ThreeSumApsp.WordRam
end ThreeSumApsp.WordRam

section


/-!
# Proof rules for the light language

Ends lim P d s σ T Q says: the statement s, started in σ, ends within T steps in a state that
satisfies Q.  There is one rule for each construct; a rule turns a goal about a statement into goals
about its parts, so a proof follows the text of the program from top to bottom.  Recursion needs no
rule: a statement about a recursive procedure is proved by induction (in Lean) on a measure, and the
rule for calls unfolds the body.

There are three rules for loops: with an invariant indexed by the number of the round and a cost for
each round (Ends.while), the same with one cost for all rounds (Ends.whileConst), and, for a loop
whose number of rounds depends on the data, with a quantity that every round decreases
(Ends.whileVariant).

The file also has the basic facts about runs (a run stays a run when procedures are appended to the
program), notation for writing programs, the simplification set
`light_norm`, and the standing assumptions `Std` about the limits.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Runs -/

/-- A procedure of a program is a procedure, with the same number, of the program with more
procedures appended. -/
theorem getElem?_append_of_eq_some {P : Program} {p : ℕ} {body : Stmt} (h : P[p]? = some body)
    (R : Program) : (P ++ R)[p]? = some body := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
  exact h




























/-! ## The rules -/






/-- More time and a weaker conclusion. -/
theorem Ends.mono {s σ T T' Q Q'} (h : Ends lim P d s σ T Q) (hT : T ≤ T')
    (hQ : ∀ σ', Q σ' → Q' σ') : Ends lim P d s σ T' Q' := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', c, he, hc.trans hT, hQ _ hq⟩







theorem Ends.skip {σ T} {Q : State → Prop} (h : Q σ) : Ends lim P d .skip σ T Q :=
  ⟨σ, 0, .skip, Nat.zero_le _, h⟩

theorem Ends.set {σ T x e} {Q : State → Prop} (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) }) : Ends lim P d (.set x e) σ T Q :=
  ⟨_, _, .set hs, hT, h⟩







theorem Ends.seq {σ T s₁ s₂} {Q : State → Prop} (T₁ T₂ : ℕ)
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q) (hT : T₁ + T₂ ≤ T) :
    Ends lim P d (.seq s₁ s₂) σ T Q := by
  obtain ⟨σ', c₁, he₁, hc₁, σ'', c₂, he₂, hc₂, hq⟩ := h
  exact ⟨σ'', _, .seq he₁ he₂, by omega, hq⟩

theorem Ends.ite {σ T c s₁ s₂} {Q : State → Prop} (T' : ℕ) (hs : c.Safe lim σ)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T' Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T' Q)
    (hT : c.cost + 1 + T' ≤ T) : Ends lim P d (.ite c s₁ s₂) σ T Q := by
  by_cases hv : c.Holds σ
  · obtain ⟨σ', k, he, hk, hq⟩ := h₁ hv
    exact ⟨σ', _, .iteTrue hs hv he, by omega, hq⟩
  · obtain ⟨σ', k, he, hk, hq⟩ := h₂ hv
    exact ⟨σ', _, .iteFalse hs hv he, by omega, hq⟩
















































































/-- Calls: verify the body from the frame made of the arguments. -/
theorem Ends.call {σ T p args x body} {Q : State → Prop} (T' : ℕ) (ha : ∀ e ∈ args, e.Safe lim σ)
    (hp : P[p]? = some body) (hd : d < lim.depth)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T'
      fun σ' => Q ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T) : Ends lim P d (.call p args x) σ T Q := by
  obtain ⟨σ', k, he, hk, hq⟩ := h
  exact ⟨_, _, .call ha hp hd he, by omega, hq⟩

/-! ## Notation for writing programs

Not trusted: a theorem about a program does not depend on how the program was typed in. -/







-- (notation removed: already declared in the imported definitions) 
-- (notation removed: already declared in the imported definitions) 
-- (notation removed: already declared in the imported definitions) 
-- (notation removed: already declared in the imported definitions) 
-- (notation removed: already declared in the imported definitions) 
-- (notation removed: already declared in the imported definitions) 



-- (notation removed: already declared in the imported definitions) 








/-! ## Simplification -/

attribute [simp] Expr.val Expr.cost Expr.Safe Op.eval Cond.Holds Cond.cost Cond.Safe frame
















/-! ## The limits -/
























end Light

end
end

section


/-!
# Derived rules: time that is not typed, blocks, counting loops

The rules of this file spare the typing of step counts.  Ends.next gives the first statement its
time and the rest of the program what is left; Ends.setThen, Ends.storeThen and Ends.iteThen do the
same for one assignment, store or branch, and Ends.setLast, Ends.storeLast and Ends.iteLast treat
the last statement of a program.  `Ends.pieceThen` and `Ends.pieceLast` are the two forms for a
piece of the program that has a lemma of its own.  In every rule the main premises come first, then
the side conditions, and last the comparison of times.  The comparison has the default proof
`light_time`, safety conditions have the default proof `light_side`.

A block is a statement without loops and calls.  s.Runs lim σ R says that the block s runs safely
from σ and ends in a state that satisfies R; Ends.block turns this into a fact about time, with the
cost computed. Ends.whileBlock is the rule for a loop whose body is a block.

Stmt.for i hi body is the loop "for i = 0, …, hi - 1 do body".  The rule Ends.for owns the counter:
the safety of the test and of the increment and the number of steps of the loop are settled here,
once. Ends.forMem is the common case in which the body changes no local variable, so that the
invariant speaks about the memory only.  The three parts of every loop rule are called start, round
and done.  A loop rule is told a bound b on the steps of a round; for a round that is a block with
a name, say xRound, this is xRound.blockCost.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Blocks -/




































/-! ## The default proofs -/



































/-! ## Rules for blocks -/















































/-! ## Sequencing: what is left of the time goes to the rest of the program -/

/-- The first statement gets T₁ steps, the rest of the program what is left of T. -/
theorem Ends.next {σ : State} {T : ℕ} {s₁ s₂ : Stmt} {Q : State → Prop} (T₁ : ℕ)
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' (T - T₁) Q)
    (hT : T₁ ≤ T := by first
                           |
                             ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                   List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                               (first
                                 | omega
                                 | ((ring_nf); (omega))))
                           | omega
                           |
                             (simp [] <;>
                                 first
                                 | omega
                                 | ((ring_nf); (omega)))) : Ends lim P d ((Light.Stmt.seq s₁ s₂)) σ T Q :=
  Ends.seq T₁ (T - T₁) h (by omega)

/-- Brackets do not matter: a piece of several statements, followed by the rest of the program, is
run statement by statement. -/
theorem Ends.seqAssoc {σ : State} {T : ℕ} {s₁ s₂ s₃ : Stmt} {Q : State → Prop}
    (h : Ends lim P d ((Light.Stmt.seq s₁ (Light.Stmt.seq s₂ s₃))) σ T Q) : Ends lim P d ((Light.Stmt.seq (Light.Stmt.seq s₁ s₂) s₃)) σ T Q := by
  obtain ⟨σ', _, he, hc, hq⟩ := h
  cases he with
  | seq he₁ he₂₃ =>
    cases he₂₃ with
    | seq he₂ he₃ => exact ⟨σ', _, .seq (.seq he₁ he₂) he₃, by omega, hq⟩

/-- A `skip` before the rest of the program takes no step. -/
theorem Ends.skipThen {σ : State} {T : ℕ} {s : Stmt} {Q : State → Prop} (h : Ends lim P d s σ T Q) :
    Ends lim P d ((Light.Stmt.seq .skip s)) σ T Q :=
  Ends.seq 0 T (Ends.skip h) (by omega)

/-- A `skip` may be put behind a statement. -/
theorem Ends.skipLast {σ : State} {T : ℕ} {s : Stmt} {Q : State → Prop}
    (h : Ends lim P d ((Light.Stmt.seq s .skip)) σ T Q) : Ends lim P d s σ T Q := by
  obtain ⟨σ', _, he, hc, hq⟩ := h
  cases he with
  | seq he₁ he₂ =>
    cases he₂
    exact ⟨σ', _, he₁, by omega, hq⟩

/-- A program that is defined as a sequence may be treated as the sequence. -/
theorem Ends.seqSelf {σ : State} {T : ℕ} {s₁ s₂ : Stmt} {Q : State → Prop}
    (h : Ends lim P d ((Light.Stmt.seq s₁ s₂)) σ T Q) : Ends lim P d ((Light.Stmt.seq s₁ s₂)) σ T Q :=
  h












































/-- A branch at the end of the program: both sides get the steps that the test leaves. -/
theorem Ends.iteLast {σ : State} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop}
    (h₁ : c.Holds σ → Ends lim P d s₁ σ (T - (c.cost + 1)) Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ (T - (c.cost + 1)) Q)
    (hs : c.Safe lim σ := by (((try have := Light.Std.space_le (by assumption)));
                                ((try have := Light.Std.const_le (by assumption)));
                                (simp [Light.Limits.Addr, abs_le, -abs_mul, ] <;> omega))) (hT : c.cost + 1 ≤ T := by first
                                                                                                                        |
                                                                                                                          ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                                                                                                                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                                                                                                            (first
                                                                                                                              | omega
                                                                                                                              | ((ring_nf); (omega))))
                                                                                                                        | omega
                                                                                                                        |
                                                                                                                          (simp [] <;>
                                                                                                                              first
                                                                                                                              | omega
                                                                                                                              | ((ring_nf); (omega)))) :
    Ends lim P d (.ite c s₁ s₂) σ T Q :=
  Ends.ite _ hs h₁ h₂ (by omega)

























/-! ## Loops whose body is a block -/














/-! ## Counting loops -/











































































end Light

end
end

section


/-!
# Local variables as a list

In the proof of a procedure body the state is written out as ⟨frame [a, b, …], μ⟩: the list
holds the local variables 0, 1, …, and all further ones are 0.  An assignment to local x replaces
entry x of the list (setLocal).  The rules of this file treat one statement each.  They are told the
value that is assigned or stored, and they ask for one fact about each expression: that its
evaluation stays within the limits and gives this value (Expr.Gives).  This fact and the comparison
of the costs are proved by default from the hypotheses in the context.  Ends.forFrame and
Ends.forShape are the rules for counting loops in this form.  In the names of the rules, To says
that the state is ⟨frame l, μ⟩.

Locals by name, and locals whose values do not matter:

* `setLocals l [(x, a), (y, b), …]` is the list `l` after the assignments `x := a`, `y := b`, ….
  With the names of the locals for `x`, `y`, … it describes the locals of a procedure by name:
  `setLocals [] [(Size, n), (Bound, U), …]`.
* `updateLocals loc [(x, a), (y, b), …]` is the same for locals that are not given as a list.  A
  lemma about a piece of text that several procedures share is stated for arbitrary locals `loc`.
* `refreshLocals l loc xs` is the list `l` with the entries `xs` read from `loc`.
* `LocalsBut xs l loc` says that `loc` agrees with `frame l` except perhaps at the locals `xs`.  In
  an invariant, `xs` are the scratch variables.  `Ends.asFrame` goes from such locals to a list, and
  `LocalsBut.of_eq` comes back.
* `Ends.pieceTo` and `Ends.pieceToThen` use a lemma about a piece of text that assigns only the
  locals `xs`: afterwards the locals are `refreshLocals l loc' xs`, where `loc'` are the locals of
  which the lemma speaks.  The lemma need not mention the locals that the piece does not assign.
* `Ends.forScratch` is the rule for a counting loop whose body may change the scratch variables
  `xs`: the round says nothing about the locals.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The list of the locals -/









/-- Reading a local after an assignment. -/
theorem frame_setLocal : ∀ (l : List ℤ) (x : ℕ) (z : ℤ) (y : ℕ),
    frame (setLocal l x z) y = if y = x then z else frame l y
  | [], 0, z, 0 => by simp
  | [], 0, z, y + 1 => by simp
  | [], x + 1, z, 0 => by simp
  | [], x + 1, z, y + 1 => by simpa using frame_setLocal [] x z y
  | a :: l, 0, z, 0 => by simp
  | a :: l, 0, z, y + 1 => by simp
  | a :: l, x + 1, z, 0 => by simp
  | a :: l, x + 1, z, y + 1 => by simpa using frame_setLocal l x z y

/-- An assignment to a local, in terms of the list. -/
theorem update_frame_setLocal (l : List ℤ) (x : ℕ) (z : ℤ) :
    Function.update (frame l) x z = frame (setLocal l x z) := by
  funext y
  rw [frame_setLocal, Function.update_apply]











/-! ## The value of an expression -/





/-! ## One statement -/

section rules

variable {l : List ℤ} {μ : ℕ → ℤ} {T : ℕ} {Q : State → Prop}














/-- `x := e`, where e gives z. -/
theorem Ends.setTo {x : ℕ} {e : Expr} (z : ℤ) (h : Q ⟨frame (setLocal l x z), μ⟩)
    (he : e.Gives lim ⟨frame l, μ⟩ z := by (((try have := Light.Std.space_le (by assumption)));
                                                  ((try have := Light.Std.const_le (by assumption)));
                                                  (simp [Light.Limits.Addr, abs_le, -abs_mul, ] <;> omega)))
    (hT : e.cost + 1 ≤ T := by first
                                 |
                                   ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                         List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                     (first
                                       | omega
                                       | ((ring_nf); (omega))))
                                 | omega
                                 |
                                   (simp [] <;>
                                       first
                                       | omega
                                       | ((ring_nf); (omega)))) :
    Ends lim P d (.set x e) ⟨frame l, μ⟩ T Q := by
  refine Ends.set he.1 hT ?_
  rw [he.2]
  simp only [update_frame_setLocal]
  exact h

/-- `x := e ; s`, where e gives z.  The rest s of the text gets the steps that are left. -/
theorem Ends.setToThen {x : ℕ} {e : Expr} {s : Stmt} (z : ℤ)
    (h : Ends lim P d s ⟨frame (setLocal l x z), μ⟩ (T - (e.cost + 1)) Q)
    (he : e.Gives lim ⟨frame l, μ⟩ z := by (((try have := Light.Std.space_le (by assumption)));
                                                  ((try have := Light.Std.const_le (by assumption)));
                                                  (simp [Light.Limits.Addr, abs_le, -abs_mul, ] <;> omega)))
    (hT : e.cost + 1 ≤ T := by first
                                 |
                                   ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                         List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                     (first
                                       | omega
                                       | ((ring_nf); (omega))))
                                 | omega
                                 |
                                   (simp [] <;>
                                       first
                                       | omega
                                       | ((ring_nf); (omega)))) :
    Ends lim P d ((Light.Stmt.seq (.set x e) s)) ⟨frame l, μ⟩ T Q :=
  Ends.next _ (Ends.setTo z h he le_rfl) hT



















































































end rules

/-! ## Locals by name, and locals whose values do not matter -/




































































section
variable {xs : List ℕ} {l l' : List ℤ} {loc μ : ℕ → ℤ}

























/-! ## A piece of program text with a lemma of its own -/

variable {T T₁ : ℕ} {s s₁ s₂ : Stmt} {Q R : State → Prop}































/-! ## Counting loops with scratch variables -/













































end

end Light

end
end

section


/-!
# Calls

Meets lim P p d vals μ T R is the specification of a procedure: procedure number p of the program P,
run at depth d on the arguments vals in the memory μ, ends within T steps with a result and a memory
that satisfy R. A routine is proved to meet such a specification (Meets.of_body), and a caller uses
the specification only, so that the proof of a caller does not depend on the body of a callee.

The specification of a routine x, as its callers assume it, has the form
`∀ (data) μ, hypotheses → ∀ d, d + k ≤ lim.depth → Meets lim P p d vals μ T R`.  Here k is the
number of levels of calls that x needs below itself, and d, the depth at which the body of x runs,
comes last.

There is one rule for calls, in four forms.  It is told the fact about the callee, from which it
reads the values of the arguments, the time and what holds afterwards, and it asks for what follows
the call.  Three side goals have default proofs: the arguments are safe and have these values, one
more level of calls is allowed, and the time suffices.  Ends.callTo and Ends.callToThen are the rule
for a state ⟨frame l, μ⟩; Ends.callLast and Ends.callThen are the same for local variables that are
not given as a list.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Specifications of procedures -/







section
variable {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {T T' : ℕ} {R R' : ℤ → (ℕ → ℤ) → Prop}






























end

/-! ## The rule for calls -/

section
variable {loc μ : ℕ → ℤ} {l : List ℤ} {T T' p x : ℕ} {args : List Expr} {vals : List ℤ}
  {R : ℤ → (ℕ → ℤ) → Prop} {Q : State → Prop} {s : Stmt}

/-- `x := p(args)`, where the arguments give vals.  The procedure runs at depth d + 1. -/
theorem Ends.callLast (hp : Meets lim P p (d + 1) vals μ T' R)
    (h : ∀ r μ', R r μ' → Q ⟨Function.update loc x r, μ'⟩)
    (ha : (∀ e ∈ args, e.Safe lim ⟨loc, μ⟩) ∧ args.map (·.val ⟨loc, μ⟩) = vals := by (((try have := Light.Std.space_le (by assumption)));
                                                                                                        ((try have := Light.Std.const_le (by assumption)));
                                                                                                        (simp [Light.Limits.Addr, abs_le, -abs_mul, ] <;> omega)))
    (hd : d < lim.depth := by omega)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T := by first
                                                        |
                                                          ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                                                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                                            (first
                                                              | omega
                                                              | ((ring_nf); (omega))))
                                                        | omega
                                                        |
                                                          (simp [] <;>
                                                              first
                                                              | omega
                                                              | ((ring_nf); (omega)))) :
    Ends lim P d (.call p args x) ⟨loc, μ⟩ T Q := by
  obtain ⟨body, hb, he⟩ := hp
  obtain ⟨hs, rfl⟩ := ha
  exact Ends.call T' hs hb hd (he.mono le_rfl fun _ hR => h _ _ hR) hT











/-- `x := p(args)`, with the local variables as a list.  The procedure runs at depth d + 1. -/
theorem Ends.callTo (hp : Meets lim P p (d + 1) vals μ T' R)
    (h : ∀ r μ', R r μ' → Q ⟨frame (setLocal l x r), μ'⟩)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals := by
      (((try have := Light.Std.space_le (by assumption)));
        ((try have := Light.Std.const_le (by assumption)));
        (simp [Light.Limits.Addr, abs_le, -abs_mul, ] <;> omega)))
    (hd : d < lim.depth := by omega)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T := by first
                                                        |
                                                          ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                                                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                                            (first
                                                              | omega
                                                              | ((ring_nf); (omega))))
                                                        | omega
                                                        |
                                                          (simp [] <;>
                                                              first
                                                              | omega
                                                              | ((ring_nf); (omega)))) :
    Ends lim P d (.call p args x) ⟨frame l, μ⟩ T Q :=
  Ends.callLast hp (fun r μ' hR => update_frame_setLocal l x r ▸ h r μ' hR) ha hd hT

/-- `x := p(args) ; s`, with the local variables as a list.  The procedure runs at depth d + 1. -/
theorem Ends.callToThen (hp : Meets lim P p (d + 1) vals μ T' R)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨frame (setLocal l x r), μ'⟩
      (T - ((args.map Expr.cost).sum + 2 + T')) Q)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals := by
      (((try have := Light.Std.space_le (by assumption)));
        ((try have := Light.Std.const_le (by assumption)));
        (simp [Light.Limits.Addr, abs_le, -abs_mul, ] <;> omega)))
    (hd : d < lim.depth := by omega)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T := by first
                                                        |
                                                          ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                                                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                                            (first
                                                              | omega
                                                              | ((ring_nf); (omega))))
                                                        | omega
                                                        |
                                                          (simp [] <;>
                                                              first
                                                              | omega
                                                              | ((ring_nf); (omega)))) :
    Ends lim P d ((Light.Stmt.seq (.call p args x) s)) ⟨frame l, μ⟩ T Q :=
  Ends.next _ (Ends.callTo hp h ha hd le_rfl) hT

end

end Light

end
end

section


/-!
# Running the word RAM: words, steps, pieces of code, straight-line code, branches

What the proofs about compiled code need to know about the word RAM in which the paper's claims are
stated.

* **Words.**  `wd W v` is the word of the integer v.  If v is in the range of signed words
  (`InRange`), the word gives back v (`toInt_wd`).
* **Steps.**  The end statement defines only whole runs (`exec`).  A configuration (`Cfg`) and a
  single step (`step`) are defined here; `exec_succ_of_step` and `exec_succ_of_verdict` say that
  `exec` takes one step at a time.
* **Runs.**  `Steps P n c c'`: exactly n steps lead from c to c', none of them a verdict.
  Runs are composed by `Steps.trans`; a run that ends before a verdict gives the value of `exec`
  (`exec_of_steps`), and more time does not change that value (`exec_mono`).
* **Code.**  `CodeAt P pos l`: the program P has the instructions of the list l from position pos
  on.
* **Straight-line code.**  Six instructions only change the memory (`Straight`, `effect`); a list
  of them runs through in its length (`steps_straight`).
* **Known numbers.**  On cells that hold the words of known numbers, an instruction writes the word
  of a known number: `effect_add`, …, `effect_store` for the memory; `steps_add`, `steps_sub`,
  `steps_load`, `steps_store` for the step.
* **Branches and verdicts.**  A branch on a cell that holds a known number is `steps_bltz`;
  `Steps.branch` turns its two outcomes into the two outcomes of a test.  The verdicts are
  `step_accept` and `step_reject`.
* **Framing.**  `AgreeOutside s m m'`: the memories m and m' are equal outside the set s of cells.
  For code without stores such a set can be read off the text (`WritesIn`, `agreeOutside_effects`).
-/

@[expose] public section

namespace ThreeSumApsp.WordRam

open EndStatement (Instr exec loadWords)

variable {W : ℕ} {P : List Instr}

/-! ## Words -/







/-- The word of a number in the range of words, read as a signed number, is that number. -/
theorem toInt_wd {v : ℤ} (h : InRange W v) : (wd W v).toInt = v := by
  obtain ⟨hlo, hhi⟩ := h
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> linarith

/-- Every word is the word of its signed value. -/
theorem wd_toInt (w : BitVec W) : wd W w.toInt = w := BitVec.ofInt_toInt

private theorem wd_add (a b : ℤ) : wd W a + wd W b = wd W (a + b) := (BitVec.ofInt_add a b).symm

private theorem wd_mul (a b : ℤ) : wd W a * wd W b = wd W (a * b) := (BitVec.ofInt_mul a b).symm

private theorem wd_sub (a b : ℤ) : wd W a - wd W b = wd W (a - b) := by
  rw [sub_eq_add_neg a b, wd, wd, wd, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem wd_one : (1 : BitVec W) = wd W 1 := BitVec.eq_of_toNat_eq rfl

/-- Numbers of absolute value at most B are in the range of words if 2 B < 2^W. -/
theorem inRange_of_abs_le {v B : ℤ} (hB : 2 * B < (2 : ℤ) ^ W) (h : |v| ≤ B) : InRange W v := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  constructor <;> linarith

/-- The initial memory holds the input in the cells 0, 1, 2, …, followed by zeros. -/
theorem loadWords_mem_nat (W : ℕ) (ws : List ℤ) (a : ℕ) :
    loadWords W ws (a : ℤ) = wd W (ws.getD a 0) := by
  simp [loadWords, show ¬ ((a : ℤ) < 0) by omega]

/-- The negative cells of the initial memory hold zeros. -/
theorem loadWords_mem_neg (W : ℕ) (ws : List ℤ) {a : ℤ} (ha : a < 0) :
    loadWords W ws a = wd W 0 := by
  simp [loadWords, ha]

/-! ## Configurations and single steps -/






















/-! ## Runs -/






theorem Steps.refl (c : Cfg W) : Steps P 0 c c := rfl

private theorem Steps.one {c c' : Cfg W} (h : step P c = .inl c') : Steps P 1 c c' := ⟨c', h, rfl⟩

/-- One run after the other. -/
theorem Steps.trans {n k : ℕ} {c c₁ c₂ : Cfg W} (h₁ : Steps P n c c₁) (h₂ : Steps P k c₁ c₂) :
    Steps P (n + k) c c₂ := by
  induction n generalizing c with
  | zero => obtain rfl := h₁; simpa using h₂
  | succ n ih =>
    obtain ⟨c', hs, hr⟩ := h₁
    rw [Nat.add_right_comm]
    exact ⟨c', hs, ih hr⟩

/-- A run, with its last position written differently. -/
theorem Steps.cast_pos {n p p' : ℕ} {c : Cfg W} {m : ℤ → BitVec W} (h : Steps P n c ⟨p, m⟩)
    (hp : p = p') : Steps P n c ⟨p', m⟩ := hp ▸ h

/-- A run, with its number of steps written differently. -/
theorem Steps.cast_count {n n' : ℕ} {c c' : Cfg W} (h : Steps P n c c') (hn : n = n') :
    Steps P n' c c' := hn ▸ h

/-- Within no steps there is no verdict. -/
theorem exec_zero (c : Cfg W) : exec P 0 c.pc c.mem = none := by rw [exec]

private theorem exec_succ (t : ℕ) (c : Cfg W) : exec P (t + 1) c.pc c.mem =
    match step P c with
    | .inr verdict => some (verdict, c.mem)
    | .inl next => exec P t next.pc next.mem := by
  rw [exec, step]
  cases P.getD c.pc .reject <;> rfl

/-- A step that gives a verdict ends the run. -/
theorem exec_succ_of_verdict {c : Cfg W} {v : Bool} (h : step P c = .inr v) (t : ℕ) :
    exec P (t + 1) c.pc c.mem = some (v, c.mem) := by rw [exec_succ, h]

/-- After a step that gives no verdict the run goes on, with one step less. -/
theorem exec_succ_of_step {c c' : Cfg W} (h : step P c = .inl c') (t : ℕ) :
    exec P (t + 1) c.pc c.mem = exec P t c'.pc c'.mem := by rw [exec_succ, h]

/-- A run that reaches a verdict. -/
theorem exec_of_steps {n : ℕ} {c c' : Cfg W} {v : Bool} (h : Steps P n c c')
    (hv : step P c' = .inr v) : exec P (n + 1) c.pc c.mem = some (v, c'.mem) := by
  induction n generalizing c with
  | zero =>
    obtain rfl := h
    exact exec_succ_of_verdict hv 0
  | succ n ih =>
    obtain ⟨c₁, hs, hr⟩ := h
    rw [exec_succ_of_step hs]
    exact ih hr

/-- More time does not change the outcome of a run. -/
theorem exec_mono {t t' : ℕ} {c : Cfg W} {r : Bool × (ℤ → BitVec W)}
    (h : exec P t c.pc c.mem = some r) (ht : t ≤ t') : exec P t' c.pc c.mem = some r := by
  induction t generalizing c t' with
  | zero => simp [exec_zero] at h
  | succ t ih =>
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    cases hs : step P c with
    | inr v => rwa [exec_succ_of_verdict hs] at h ⊢
    | inl n =>
      rw [exec_succ_of_step hs] at h ⊢
      exact ih h (by omega)

/-! ## Pieces of code -/



















/-- The first instruction of a piece of code is the one that the machine finds at its position. -/
theorem CodeAt.head {pos : ℕ} {i : Instr} {l : List Instr} (h : CodeAt P pos (i :: l)) :
    P.getD pos .reject = i := by
  obtain ⟨r, hr⟩ := h
  have : (P.drop pos)[0]? = some i := by rw [← hr]; rfl
  rw [List.getElem?_drop, Nat.add_zero] at this
  rw [List.getD_eq_getElem?_getD, this]
  rfl

/-- A piece of code without its first instruction. -/
theorem CodeAt.tail {pos : ℕ} {i : Instr} {l : List Instr} (h : CodeAt P pos (i :: l)) :
    CodeAt P (pos + 1) l :=
  CodeAt.right (l₁ := [i]) h





/-! ## Straight-line code -/




















-- effects_nil / effects_cons: already declared in Def_APSP299791_Defs1

theorem effects_append (l₁ l₂ : List Instr) (m : ℤ → BitVec W) :
    effects (l₁ ++ l₂) m = effects l₂ (effects l₁ m) := by
  simp [effects, List.foldl_append]

private theorem step_straight {c : Cfg W} {i : Instr} (h : P.getD c.pc .reject = i)
    (hi : Straight i) : step P c = .inl ⟨c.pc + 1, effect i c.mem⟩ := by
  have write (a : ℤ) (v : BitVec W) :
      (fun x => if x = a then v else c.mem x) = Function.update c.mem a v := by
    funext x
    simp [Function.update_apply]
  cases i <;> simp only [Straight] at hi <;> simp only [step, h, effect, write, wd_one]

/-- One instruction that only changes the memory. -/
private theorem steps_instr {rest : List Instr} {pos : ℕ} {i : Instr}
    (hcode : CodeAt P pos (i :: rest)) (hi : Straight i) (m : ℤ → BitVec W) :
    Steps P 1 ⟨pos, m⟩ ⟨pos + 1, effect i m⟩ :=
  Steps.one (step_straight hcode.head hi)

/-- A list of instructions that only change the memory. -/
theorem steps_straight (l : List Instr) (pc : ℕ) (m : ℤ → BitVec W) (hcode : CodeAt P pc l)
    (hl : ∀ i ∈ l, Straight i) : Steps P l.length ⟨pc, m⟩ ⟨pc + l.length, effects l m⟩ := by
  induction l generalizing pc m with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.forall_mem_cons.1 hl
    exact ⟨_, step_straight hcode.head hi,
      (ih (pc + 1) (effect i m) hcode.tail hl).cast_pos (by rw [List.length_cons]; omega)⟩

/-! ## Single instructions on cells that hold known numbers -/

section known

variable {m : ℤ → BitVec W} {i j k a b : ℤ}

/-- The only constant. -/
theorem effect_one (i : ℤ) : effect (.one i) m = Function.update m i (wd W 1) := rfl

/-- The sum of two known numbers. -/
theorem effect_add (i : ℤ) (hj : m j = wd W a) (hk : m k = wd W b) :
    effect (.add i j k) m = Function.update m i (wd W (a + b)) := by
  rw [effect, hj, hk, wd_add]

/-- The difference of two known numbers. -/
theorem effect_sub (i : ℤ) (hj : m j = wd W a) (hk : m k = wd W b) :
    effect (.sub i j k) m = Function.update m i (wd W (a - b)) := by
  rw [effect, hj, hk, wd_sub]

/-- The product of two known numbers. -/
theorem effect_mul (i : ℤ) (hj : m j = wd W a) (hk : m k = wd W b) :
    effect (.mul i j k) m = Function.update m i (wd W (a * b)) := by
  rw [effect, hj, hk, wd_mul]

/-- Loading from the address a that the cell j holds. -/
theorem effect_load (i : ℤ) (hj : m j = wd W a) (ha : InRange W a) :
    effect (.load i j) m = Function.update m i (m a) := by
  rw [effect, hj, toInt_wd ha]

/-- Storing at the address a that the cell i holds. -/
theorem effect_store (j : ℤ) (hi : m i = wd W a) (ha : InRange W a) :
    effect (.store i j) m = Function.update m a (m j) := by
  rw [effect, hi, toInt_wd ha]

theorem steps_add {rest : List Instr} {pos : ℕ} (hcode : CodeAt P pos (.add i j k :: rest))
    (hj : m j = wd W a) (hk : m k = wd W b) :
    Steps P 1 ⟨pos, m⟩ ⟨pos + 1, Function.update m i (wd W (a + b))⟩ :=
  effect_add i hj hk ▸ steps_instr hcode trivial m

theorem steps_sub {rest : List Instr} {pos : ℕ} (hcode : CodeAt P pos (.sub i j k :: rest))
    (hj : m j = wd W a) (hk : m k = wd W b) :
    Steps P 1 ⟨pos, m⟩ ⟨pos + 1, Function.update m i (wd W (a - b))⟩ :=
  effect_sub i hj hk ▸ steps_instr hcode trivial m

theorem steps_load {rest : List Instr} {pos : ℕ} (hcode : CodeAt P pos (.load i j :: rest))
    (hj : m j = wd W a) (ha : InRange W a) :
    Steps P 1 ⟨pos, m⟩ ⟨pos + 1, Function.update m i (m a)⟩ :=
  effect_load i hj ha ▸ steps_instr hcode trivial m

theorem steps_store {rest : List Instr} {pos : ℕ} (hcode : CodeAt P pos (.store i j :: rest))
    (hi : m i = wd W a) (ha : InRange W a) :
    Steps P 1 ⟨pos, m⟩ ⟨pos + 1, Function.update m a (m j)⟩ :=
  effect_store j hi ha ▸ steps_instr hcode trivial m

end known

/-! ## Branches and verdicts -/

/-- A branch on a cell that holds the number v: to l if v is negative, else to the next position. -/
theorem steps_bltz {rest : List Instr} {pos l : ℕ} {c v : ℤ} {m : ℤ → BitVec W}
    (hcode : CodeAt P pos (.bltz c l :: rest)) (hc : m c = wd W v) (hv : InRange W v) :
    Steps P 1 ⟨pos, m⟩ ⟨if v < 0 then l else pos + 1, m⟩ := by
  refine Steps.one ?_
  simp only [step, hcode.head, hc, toInt_wd hv]

/-- A run that ends with a branch on the sign of v, where v is negative if and only if p fails. -/
theorem Steps.branch {n l pos pos' : ℕ} {c : Cfg W} {m : ℤ → BitVec W} {v : ℤ} {p : Prop}
    (h : Steps P n c ⟨if v < 0 then l else pos, m⟩) (hv : p ↔ ¬ v < 0) (hpos : pos = pos') :
    (p → Steps P n c ⟨pos', m⟩) ∧ (¬ p → Steps P n c ⟨l, m⟩) := by
  subst hpos
  by_cases hp : p
  · exact ⟨fun _ => by rwa [if_neg (hv.1 hp)] at h, fun h' => absurd hp h'⟩
  · exact ⟨fun h' => absurd h' hp, fun _ => by rwa [if_pos (not_not.1 (mt hv.2 hp))] at h⟩

theorem step_accept {c : Cfg W} (h : P.getD c.pc .reject = .accept) : step P c = .inr true := by
  simp only [step, h]

theorem step_reject {c : Cfg W} (h : P.getD c.pc .reject = .reject) : step P c = .inr false := by
  simp only [step, h]

/-! ## Framing -/

section framing

variable {s t : Set ℤ} {m m' m₁ m₂ m₃ : ℤ → BitVec W} {a : ℤ}




theorem AgreeOutside.refl (s : Set ℤ) (m : ℤ → BitVec W) : AgreeOutside s m m := Set.eqOn_refl m sᶜ

theorem AgreeOutside.trans (h₁ : AgreeOutside s m₁ m₂) (h₂ : AgreeOutside s m₂ m₃) :
    AgreeOutside s m₁ m₃ :=
  Set.EqOn.trans h₂ h₁

theorem AgreeOutside.mono (h : AgreeOutside s m m') (hst : s ⊆ t) : AgreeOutside t m m' :=
  Set.EqOn.mono (Set.compl_subset_compl.2 hst) h

/-- A change inside s, then a change inside t. -/
theorem AgreeOutside.trans_union (h₁ : AgreeOutside s m₁ m₂) (h₂ : AgreeOutside t m₂ m₃) :
    AgreeOutside (s ∪ t) m₁ m₃ :=
  (h₁.mono Set.subset_union_left).trans (h₂.mono Set.subset_union_right)

/-- A cell outside s is unchanged. -/
theorem AgreeOutside.cell (h : AgreeOutside s m m') (ha : a ∉ s) : m' a = m a := h ha

/-- A cell outside s still holds v. -/
theorem AgreeOutside.read (h : AgreeOutside s m m') (ha : a ∉ s) {v : BitVec W} (hv : m a = v) :
    m' a = v :=
  (h ha).trans hv

/-- Writing a cell of s. -/
theorem AgreeOutside.update (h : AgreeOutside s m m') (ha : a ∈ s) (v : BitVec W) :
    AgreeOutside s m (Function.update m' a v) :=
  fun x hx => (Function.update_of_ne (fun e : x = a => hx (e ▸ ha)) _ _).trans (h hx)







theorem WritesIn.mono {i : Instr} (h : WritesIn s i) (hst : s ⊆ t) : WritesIn t i := by
  cases i <;> first | exact hst h | exact h

private theorem agreeOutside_effect {i : Instr} (h : WritesIn s i) (m : ℤ → BitVec W) :
    AgreeOutside s m (effect i m) := by
  cases i <;>
    first | exact (AgreeOutside.refl s m).update h _ | exact AgreeOutside.refl s m | exact h.elim

/-- Code without stores changes only the cells that its instructions name as their targets. -/
theorem agreeOutside_effects {l : List Instr} (h : ∀ i ∈ l, WritesIn s i) (m : ℤ → BitVec W) :
    AgreeOutside s m (effects l m) := by
  induction l generalizing m with
  | nil => exact AgreeOutside.refl s m
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.forall_mem_cons.1 h
    exact (agreeOutside_effect hi m).trans (ih hl _)

end framing

end ThreeSumApsp.WordRam

end
end

section


/-!
# The compiler from the light language to the word RAM: cells, and the code of statements

This file holds the definitions: the cells, the code of expressions, tests, statements, calls and
returns, the length of each piece of code, and the one condition on the text of a program (its
width).  The code of a whole program, `compileProgram`, puts these pieces together.

**Cells.**  A memory cell a of the light language is the cell a ≥ 0 of the machine.  Everything else
lives in negative cells.  A whole program takes two arguments from the cells -1 and -2 (`cARG1`,
`cARG2`) and puts its result into the cell -3 (`cRESULT`); the cell -4 is not used.  Odd cells from
-5 down hold the registers of the compiled code, the temporaries T₀, T₁, … for the evaluation of
expressions, and a pool of numbers: the cell `cPool n` holds the number n, for all n up to the
largest position to return to.  Even cells hold the call stack: stack cell j is the cell -2 j
(`cStack`).  The outermost frame of a whole program begins at stack cell `mainFrame` = 4, so the
code of its statements writes no stack cell before the cell -8 and leaves the cells -1, …, -4
alone.  The lemmas about pieces of code ask less: only that a frame begins after stack cell 0.

**Numbers.**  The constants of the program text are built from their binary digits where they are
needed.  The numbers that the compiled code itself needs, offsets in a frame and positions to return
to, come from the pool: the length of the code that builds a number from its digits depends on the
number, and a position to return to depends on the lengths.

**Frames.**  With F local variables per procedure, the frame of a running procedure is given by a
number q: local variable x is the cell -2 (q + x), the position to return to is in the
cell -2 (q - 1), and the register FP holds -2 q.  A call moves q to q + F + 1.

**Jumps.**  The machine only has "branch if negative" to a fixed position.  An unconditional jump
tests a register that holds -1.  A return loads the position r to return to into the register RR and
jumps to the dispatcher, the code "RR := RR - 1; if RR < 0 go to j" for j = 0, 1, 2, …, which
arrives at position r after 2 (r + 1) steps: a constant for a fixed program.

**Calls.**  The caller evaluates the arguments into temporaries, computes the address of the new
frame, fills its local variables (arguments first, then zeros), stores the position to return to,
moves FP and jumps to the procedure.  The procedure ends with its return sequence: result into RET,
position into RR, FP back to the caller's frame, jump to the dispatcher.  Back in the caller, RET is
stored into the variable that receives the result.

**Lengths.**  A jump forward needs the length of code that is not yet written, so the lengths are
defined on the text (`Expr.size`, `Cond.size`, `Stmt.size`) and then shown to be the lengths of the
code (`length_compileExpr`, `length_compileCond`, `length_compileStmt`).
-/

@[expose] public section

namespace Light.Compiler

open EndStatement (Instr)

/-! ## Cells

The names of the registers are written in capitals, as in the comments on the code. -/



































/-! ## Expressions and tests -/

















































/-! ## Statements -/














































































/-! ## Lengths -/





















































end Compiler

/-! ## The width of a text

The compiled code gives every frame the same number F of local variables.  That is enough if F is at
least the width of every body: a number that bounds the variables, the arguments of each call, and
the temporaries that each expression needs.  Then 2 F + 1 temporaries are enough too: up to F
arguments of a call wait in temporaries while the last one is evaluated in up to F more.  "The width
is at most F" is taken apart by one lemma for each construct. -/







































section width

variable {F x p : ℕ} {o : Op} {a b e : Expr} {c : Cond} {s t : Stmt} {args : List Expr}




theorem Expr.vars_op_le_iff : (Expr.op o a b).vars ≤ F ↔ a.vars ≤ F ∧ b.vars ≤ F := max_le_iff

theorem Expr.width_le_iff : e.width ≤ F ↔ e.vars ≤ F ∧ e.height ≤ F := max_le_iff

theorem Cond.width_lt_le_iff : (Cond.lt a b).width ≤ F ↔ a.width ≤ F ∧ b.width ≤ F := max_le_iff

theorem Cond.width_eq_le_iff : (Cond.eq a b).width ≤ F ↔ a.width ≤ F ∧ b.width ≤ F := max_le_iff

theorem Stmt.width_set_le_iff : (Stmt.set x e).width ≤ F ↔ x < F ∧ e.width ≤ F := max_le_iff

theorem Stmt.width_store_le_iff : (Stmt.store a e).width ≤ F ↔ a.width ≤ F ∧ e.width ≤ F :=
  max_le_iff

theorem Stmt.width_seq_le_iff : (Stmt.seq s t).width ≤ F ↔ s.width ≤ F ∧ t.width ≤ F := max_le_iff

theorem Stmt.width_ite_le_iff :
    (Stmt.ite c s t).width ≤ F ↔ c.width ≤ F ∧ s.width ≤ F ∧ t.width ≤ F := by
  simp only [Stmt.width, max_le_iff]

theorem Stmt.width_while_le_iff : (Stmt.while c s).width ≤ F ↔ c.width ≤ F ∧ s.width ≤ F :=
  max_le_iff

theorem Stmt.width_call_le_iff :
    (Stmt.call p args x).width ≤ F ↔ x < F ∧ args.length ≤ F ∧ ∀ e ∈ args, e.width ≤ F := by
  simp only [Stmt.width, max_le_iff, maxOf_le_iff, Nat.succ_le_iff]

end width

end Light

end

section


/-!
# The cells of the compiled code, and the memories that represent a state

The memory of the machine is one array indexed by the integers, and the compiled code keeps its
registers, temporaries, pool, stack and the memory of the light language in different parts of it.
Every proof about compiled code has to know that a write to one cell leaves the others alone.  This
file settles that once.

* Sets of cells: `Temps k F` (what evaluating an expression into T_k may change), `Scratch F` (what
  any compiled code uses freely), `Constants N` (what no compiled statement changes), `Writable Z q`
  (what a statement that runs in the frame q may change), and two parts of the memory, `Stack q Q`
  and `Pool N`.  "The memories m and m' differ only inside s" is `AgreeOutside s m m'`.
* The tactic `cells` proves that two cells are different, that a cell is or is not in one of these
  sets, or that one of these sets lies in another.  The tactic `cell_read` reads a cell of a memory
  that is given by writes.
* `Sizes W` collects the numbers that never change, with the assumptions on them: the layout of the
  code, the limits, the number of stack cells, and a word size W that fits them (`Fits`).
* `Rel Z σ q m`: the memory m represents the state σ in the frame q.  The relation survives changes
  of scratch cells (`Rel.same`) and of the stack beyond the frame (`Rel.beyond`); a write to the
  cell of a local variable or to a memory cell is the same write in the state (`Rel.setLoc`,
  `Rel.setMem`).  All four come from `Rel.of_agreeOutside`.  `Framed` adds that the frame lies
  within the stack.
* Two pieces of code that occur everywhere: the jump (`steps_jump`) and the two instructions that
  store a cell in a local variable (`steps_setVar`).

**Letters**, in this file and in the files on expressions, tests, calls and the simulation.
Numbers: W is the word size, F the number of local variables of a frame, N the largest number in the
pool, Q the number of stack cells, q a frame, pos a position in the code.  The temporaries are
written T₀, T₁, …, T_j; there are 2 F + 1 of them.
Facts: m, m₁, m₂, … are memories in the order in which they arise.  Z is a `Sizes`.  R says that a
memory represents a state (`Rel`), I the same with the frame inside the stack (`Framed`).  A says
that two memories agree outside a set of cells (`AgreeOutside`); A₂ speaks of m₂.  run is a run of
the machine (`Steps`).  val, va, vb say which number a cell holds.  hcode and names that end in Code
say where a piece of code is (`CodeAt`).
-/

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr)

/-! ## The numbers that never change -/










/-- A number within the limit on words is in the range of words. -/
theorem Fits.inRange {W : ℕ} {lim : Limits} {N Q : ℕ} (hfit : Fits W lim N Q) {v : ℤ}
    (h : |v| ≤ lim.word) : InRange W v :=
  inRange_of_abs_le (by have := hfit.word; have := (abs_nonneg v).trans h; omega) h














/-! ## Sets of cells -/



























/-! The temporaries, the stack and the pool are arithmetic progressions of cells. -/

theorem mem_temps_iff {k F : ℕ} {a : ℤ} :
    a ∈ Temps k F ↔ a = cADDR ∨ cT (2 * F) ≤ a ∧ a ≤ cT k ∧ 4 ∣ cT 0 - a := by
  simp only [Temps, cT, Set.mem_ofPred_eq]
  refine or_congr_right ⟨?_, fun h => ⟨((-23 - a) / 4).toNat, ?_⟩⟩
  · rintro ⟨j, hk, hj, rfl⟩
    omega
  · omega

theorem mem_stack_iff {q Q : ℕ} {a : ℤ} :
    a ∈ Stack q Q ↔ cStack Q < a ∧ a ≤ cStack q ∧ 2 ∣ a := by
  simp only [Stack, cStack, Set.mem_ofPred_eq]
  refine ⟨?_, fun h => ⟨(-a / 2).toNat, ?_⟩⟩
  · rintro ⟨j, hq, hj, rfl⟩
    omega
  · omega

theorem mem_pool_iff {N : ℕ} {a : ℤ} :
    a ∈ Pool N ↔ cPool N ≤ a ∧ a ≤ cPool 0 ∧ 4 ∣ cPool 0 - a := by
  simp only [Pool, cPool, Set.mem_ofPred_eq]
  refine ⟨?_, fun h => ⟨((-25 - a) / 4).toNat, ?_⟩⟩
  · rintro ⟨n, hn, rfl⟩
    omega
  · omega























variable {W : ℕ} {Z : Sizes W} {F : ℕ}

/-- What an expression may change is scratch. -/
theorem temps_subset_scratch {k : ℕ} : Temps k F ⊆ Scratch F := by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                               Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                               Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                               Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                               Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                               Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                               Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                               Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                               Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                               Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                               Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                               or_false] <;>
                                                                             intros <;>
                                                                           omega)

/-- A statement may change scratch cells. -/
theorem scratch_subset_writable {q : ℕ} : Scratch Z.F ⊆ Writable Z q :=
  (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left

/-- A statement may change the stack from its frame on. -/
theorem stack_subset_writable {q : ℕ} : Stack q Z.Q ⊆ Writable Z q :=
  Set.subset_union_right.trans Set.subset_union_left

/-- A statement in a later frame may change less. -/
theorem writable_subset_writable {q q' : ℕ} (h : q ≤ q') : Writable Z q' ⊆ Writable Z q :=
  Set.union_subset_union_left _ (Set.union_subset_union_right _ (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                            Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                            or_false] <;>
                                                                          intros <;>
                                                                        omega)))

/-- A statement may change the memory cells within the limits. -/
theorem mem_writable_of_addr {q : ℕ} {a : ℤ} (h : Z.lim.Addr a) : a ∈ Writable Z q :=
  Set.mem_union_right _ h

/-! ## Addresses, and numbers that fit in a word -/

/-- The cell of the local variable x of the frame q, computed from FP and the pool. -/
theorem cStack_sub (q x : ℕ) : cStack q - ((2 * x : ℕ) : ℤ) = cStack (q + x) := by
  simp only [cStack]
  push_cast
  ring

/-- Back from the frame q + x to the frame q. -/
theorem cStack_add (q x : ℕ) : cStack (q + x) + ((2 * x : ℕ) : ℤ) = cStack q := by
  simp only [cStack]
  push_cast
  ring

/-- The stack cell before the cell q + 1. -/
theorem cStack_succ_add (q : ℕ) : cStack (q + 1) + ((2 : ℕ) : ℤ) = cStack q := cStack_add q 1

/-- The addresses of the stack fit in a word. -/
theorem Sizes.inRange_stack (Z : Sizes W) {j : ℕ} (hj : j ≤ Z.Q) : InRange W (cStack j) := by
  have hjQ : (j : ℤ) ≤ Z.Q := by exact_mod_cast hj
  constructor <;> simp only [cStack] <;> linarith [Z.fits.stack]

/-- The addresses of the memory fit in a word. -/
theorem Sizes.inRange_addr (Z : Sizes W) {a : ℤ} (h : Z.lim.Addr a) : InRange W a := by
  constructor <;> linarith [Z.fits.space, h.1, h.2]

/-- The number -1, on which every jump branches, fits in a word. -/
theorem Sizes.inRange_neg_one (Z : Sizes W) : InRange W (-1) := by
  have hN : (2 : ℤ) ≤ Z.disp := by
    exact_mod_cast (Nat.le_mul_of_pos_right 2 Z.F.succ_pos).trans Z.offsets_le
  constructor <;> linarith [Z.fits.pool_lt]

/-! ## The relation between a state of the light language and a memory of the machine -/











section Rel

variable {σ σ' : State} {q q' : ℕ} {m m' : ℤ → BitVec W}

/-- After a change that spares the numbers 1, 0, -1 and the pool, the new memory represents a state
as soon as FP, the local variables and the memory cells are right. -/
theorem Rel.of_agreeOutside {s : Set ℤ} (R : Rel Z σ q m) (A : AgreeOutside s m m')
    (hs : s ⊆ (Constants Z.disp)ᶜ) (hfp : m' cFP = wd W (cStack q'))
    (hloc : ∀ x < Z.F, m' (cStack (q' + x)) = wd W (σ'.loc x))
    (hmem : ∀ a < Z.lim.space, m' (a : ℤ) = wd W (σ'.mem a)) : Rel Z σ' q' m' := by
  have keep {a : ℤ} (ha : a ∈ Constants Z.disp) : m' a = m a := A.cell fun h => hs h ha
  exact {
    one := (keep (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                             Light.Compiler.Scratch, Light.Compiler.Writable,
                             Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                             Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                             Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                             Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                             Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                             Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                             Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                             Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                             Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                             or_false] <;>
                           intros <;>
                         omega))).trans R.one
    zero := (keep (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                              Light.Compiler.Scratch, Light.Compiler.Writable,
                              Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                              Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                              Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                              Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                              Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                              Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                              Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                              Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                              Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                              or_false] <;>
                            intros <;>
                          omega))).trans R.zero
    neg := (keep (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                             Light.Compiler.Scratch, Light.Compiler.Writable,
                             Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                             Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                             Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                             Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                             Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                             Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                             Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                             Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                             Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                             or_false] <;>
                           intros <;>
                         omega))).trans R.neg
    pool := fun n hn => (keep (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                          Light.Compiler.Scratch, Light.Compiler.Writable,
                                          Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                          Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                          Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                          Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                          Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                          Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                          Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                          or_false] <;>
                                        intros <;>
                                      omega))).trans (R.pool n hn)
    fp := hfp
    loc := hloc
    mem := hmem }

/-- A memory that differs only in scratch cells represents the same state. -/
theorem Rel.same (R : Rel Z σ q m) (A : AgreeOutside (Scratch Z.F) m m') : Rel Z σ q m' :=
  R.of_agreeOutside A (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                  Light.Compiler.Scratch, Light.Compiler.Writable,
                                  Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                  Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                  Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                  Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                  Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                  Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                  Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                  Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                  Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                  or_false] <;>
                                intros <;>
                              omega)) (A.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                          Light.Compiler.Scratch, Light.Compiler.Writable,
                                                          Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                          Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                          Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                          Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                          Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                          Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                          Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                          or_false] <;>
                                                        intros <;>
                                                      omega)) R.fp)
    (fun x hx => A.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                    or_false] <;>
                                  intros <;>
                                omega)) (R.loc x hx)) fun a ha => A.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                     Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                     Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                     Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                     Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                     Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                     Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                     Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                     Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                     Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                     Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                     or_false] <;>
                                                                                   intros <;>
                                                                                 omega)) (R.mem a ha)

/-- A memory that differs only in scratch cells and in the stack beyond the frame represents the
same state.  (Here and below 1 ≤ q is needed because stack cell 0 is memory cell 0.) -/
theorem Rel.beyond (R : Rel Z σ q m) (hq : 1 ≤ q)
    (A : AgreeOutside (Scratch Z.F ∪ Stack (q + Z.F) Z.Q) m m') : Rel Z σ q m' :=
  R.of_agreeOutside A (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                  Light.Compiler.Scratch, Light.Compiler.Writable,
                                  Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                  Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                  Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                  Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                  Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                  Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                  Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                  Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                  Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                  or_false] <;>
                                intros <;>
                              omega)) (A.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                          Light.Compiler.Scratch, Light.Compiler.Writable,
                                                          Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                          Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                          Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                          Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                          Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                          Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                          Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                          or_false] <;>
                                                        intros <;>
                                                      omega)) R.fp)
    (fun x hx => A.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                    or_false] <;>
                                  intros <;>
                                omega)) (R.loc x hx)) fun a ha => A.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                     Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                     Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                     Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                     Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                     Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                     Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                     Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                     Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                     Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                     Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                     or_false] <;>
                                                                                   intros <;>
                                                                                 omega)) (R.mem a ha)

/-- Writing a local variable. -/
private theorem Rel.setLoc (R : Rel Z σ q m) (hq : 1 ≤ q) (x : ℕ) (v : ℤ) :
    Rel Z { σ with loc := Function.update σ.loc x v } q
      (Function.update m (cStack (q + x)) (wd W v)) := by
  refine R.of_agreeOutside ((AgreeOutside.refl {cStack (q + x)} m).update rfl _) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                             Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                             Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                             Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                             Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                             Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                             Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                             Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                             Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                             Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                             Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                             or_false] <;>
                                                                                           intros <;>
                                                                                         omega))
    (by ((repeat
              (first
                | rw [Function.update_self]
                |
                  rw [Function.update_of_ne
                      (by
                        (simp only [Set.subset_def, Set.mem_compl_iff,
                                Light.Compiler.Constants, Light.Compiler.Scratch,
                                Light.Compiler.Writable, Light.Compiler.MainFrame,
                                Set.mem_union, Set.mem_insert_iff,
                                Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                Light.Compiler.mem_temps_iff,
                                Light.Compiler.mem_stack_iff,
                                Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                Light.Compiler.cONE, Light.Compiler.cZERO,
                                Light.Compiler.cNEG, Light.Compiler.cFP,
                                Light.Compiler.cADDR, Light.Compiler.cRET,
                                Light.Compiler.cRR, Light.Compiler.cNFP,
                                Light.Compiler.cD, Light.Compiler.cT,
                                Light.Compiler.cPool, Light.Compiler.cStack,
                                Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                false_or, or_false] <;>
                              intros <;>
                            omega))]));
          (exact R.fp))) (fun y hy => ?_) fun a ha => by ((repeat
                                                               (first
                                                                 | rw [Function.update_self]
                                                                 |
                                                                   rw [Function.update_of_ne
                                                                       (by
                                                                         (simp only [Set.subset_def, Set.mem_compl_iff,
                                                                                 Light.Compiler.Constants, Light.Compiler.Scratch,
                                                                                 Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                                                 Set.mem_union, Set.mem_insert_iff,
                                                                                 Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                                                                 Light.Compiler.mem_temps_iff,
                                                                                 Light.Compiler.mem_stack_iff,
                                                                                 Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                                                                 Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                 Light.Compiler.cONE, Light.Compiler.cZERO,
                                                                                 Light.Compiler.cNEG, Light.Compiler.cFP,
                                                                                 Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                 Light.Compiler.cRR, Light.Compiler.cNFP,
                                                                                 Light.Compiler.cD, Light.Compiler.cT,
                                                                                 Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                 Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                                                                 false_or, or_false] <;>
                                                                               intros <;>
                                                                             omega))]));
                                                           (exact R.mem a ha))
  obtain rfl | hxy := eq_or_ne y x
  · simp
  · rw [Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                           Light.Compiler.Scratch, Light.Compiler.Writable,
                                           Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                           Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                           Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                           Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                           Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                           Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                           Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                           Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                           Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                           or_false] <;>
                                         intros <;>
                                       omega))]
    exact (R.loc y hy).trans (by simp [hxy])

/-- Writing a memory cell. -/
theorem Rel.setMem (R : Rel Z σ q m) (hq : 1 ≤ q) {a : ℤ} (ha : Z.lim.Addr a) (v : ℤ) :
    Rel Z { σ with mem := Function.update σ.mem a.toNat v } q (Function.update m a (wd W v)) := by
  -- the address is not negative, so it is no register and no stack cell of the frame
  have hnonneg : 0 ≤ a := ha.1
  refine R.of_agreeOutside ((AgreeOutside.refl {a} m).update rfl _) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                or_false] <;>
                                                                              intros <;>
                                                                            omega))
    (by ((repeat
              (first
                | rw [Function.update_self]
                |
                  rw [Function.update_of_ne
                      (by
                        (simp only [Set.subset_def, Set.mem_compl_iff,
                                Light.Compiler.Constants, Light.Compiler.Scratch,
                                Light.Compiler.Writable, Light.Compiler.MainFrame,
                                Set.mem_union, Set.mem_insert_iff,
                                Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                Light.Compiler.mem_temps_iff,
                                Light.Compiler.mem_stack_iff,
                                Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                Light.Compiler.cONE, Light.Compiler.cZERO,
                                Light.Compiler.cNEG, Light.Compiler.cFP,
                                Light.Compiler.cADDR, Light.Compiler.cRET,
                                Light.Compiler.cRR, Light.Compiler.cNFP,
                                Light.Compiler.cD, Light.Compiler.cT,
                                Light.Compiler.cPool, Light.Compiler.cStack,
                                Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                false_or, or_false] <;>
                              intros <;>
                            omega))]));
          (exact R.fp))) (fun x hx => by ((repeat
                                               (first
                                                 | rw [Function.update_self]
                                                 |
                                                   rw [Function.update_of_ne
                                                       (by
                                                         (simp only [Set.subset_def, Set.mem_compl_iff,
                                                                 Light.Compiler.Constants, Light.Compiler.Scratch,
                                                                 Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                                 Set.mem_union, Set.mem_insert_iff,
                                                                 Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                                                 Light.Compiler.mem_temps_iff,
                                                                 Light.Compiler.mem_stack_iff,
                                                                 Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                                                 Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                 Light.Compiler.cONE, Light.Compiler.cZERO,
                                                                 Light.Compiler.cNEG, Light.Compiler.cFP,
                                                                 Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                 Light.Compiler.cRR, Light.Compiler.cNFP,
                                                                 Light.Compiler.cD, Light.Compiler.cT,
                                                                 Light.Compiler.cPool, Light.Compiler.cStack,
                                                                 Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                                                 false_or, or_false] <;>
                                                               intros <;>
                                                             omega))]));
                                           (exact R.loc x hx))) fun b hb => ?_
  obtain rfl | hab := eq_or_ne b a.toNat
  · simp [Int.toNat_of_nonneg hnonneg]
  · rw [Function.update_of_ne (by omega)]
    exact (R.mem b hb).trans (by simp [hab])

/-- Reading a memory cell. -/
theorem Rel.read (R : Rel Z σ q m) {a : ℤ} (ha : Z.lim.Addr a) : m a = wd W (σ.mem a.toNat) := by
  have := R.mem a.toNat (by have := ha.1; have := ha.2; omega)
  rwa [Int.toNat_of_nonneg ha.1] at this

/-- The cell to which FP points is local variable 0. -/
theorem Rel.loc_zero (R : Rel Z σ q m) (hF : 0 < Z.F) : m (cStack q) = wd W (σ.loc 0) :=
  R.loc 0 hF

end Rel








/-! ## Two pieces of code that occur everywhere -/

section code

variable {σ : State} {q pos : ℕ} {m m' : ℤ → BitVec W} {code rest : List Instr}

/-- A memory that differs only in scratch cells represents the same state in the same frame. -/
theorem Framed.same (I : Framed Z σ q m) (A : AgreeOutside (Scratch Z.F) m m') : Framed Z σ q m' :=
  ⟨I.rel.same A, I.low, I.high⟩

/-- An unconditional jump. -/
theorem steps_jump {l : ℕ} (hcode : CodeAt code pos (.bltz cNEG l :: rest))
    (hneg : m cNEG = wd W (-1)) (hr : InRange W (-1)) : Steps code 1 ⟨pos, m⟩ ⟨l, m⟩ := by
  simpa using steps_bltz hcode hneg hr

/-- The two instructions that put the content v of the cell c into the local variable x. -/
theorem steps_setVar {x : ℕ} {c v : ℤ} (I : Framed Z σ q m) (hx : x < Z.F)
    (hcode : CodeAt code pos (.sub cADDR cFP (cPool (2 * x)) :: .store cADDR c :: rest))
    (hc : m c = wd W v) (hne : c ≠ cADDR) :
    ∃ m', Steps code 2 ⟨pos, m⟩ ⟨pos + 2, m'⟩ ∧
      Rel Z { σ with loc := Function.update σ.loc x v } q m' ∧
      AgreeOutside (Writable Z q) m m' := by
  have hN := Z.offsets_le
  have hQ := I.high
  -- ADDR := FP - 2 x
  have run₁ := steps_sub (i := cADDR) hcode I.rel.fp (I.rel.pool (2 * x) (by omega))
  rw [cStack_sub] at run₁
  have A₁ := (AgreeOutside.refl (Scratch Z.F) m).update (a := cADDR) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                   Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                   Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                   Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                   Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                   Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                   Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                   Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                   Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                   Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                   Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                   or_false] <;>
                                                                                 intros <;>
                                                                               omega))
    (wd W (cStack (q + x)))
  -- the cell at ADDR := c
  have run₂ := run₁.trans (steps_store hcode.tail (Function.update_self _ _ _)
    (Z.inRange_stack (by omega)))
  rw [Function.update_of_ne hne, hc] at run₂
  exact ⟨_, run₂, (I.rel.same A₁).setLoc I.low x v,
    (A₁.mono scratch_subset_writable).update (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                           Light.Compiler.Scratch, Light.Compiler.Writable,
                                                           Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                           Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                           Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                           Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                           Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                           Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                           Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                           Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                           Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                           or_false] <;>
                                                         intros <;>
                                                       omega)) _⟩

end code

end Light.Compiler

end
end

section


/-!
# The compiler is correct on expressions

The code of an expression e, compiled for the temporary T_k, only changes the memory
(`straight_compileExpr`).  Run in a memory that represents the state σ, it leaves the value of e in
T_k and changes nothing but ADDR and the temporaries from T_k on.  That is `effects_compileExpr`,
for an expression that needs no more temporaries than there are from T_k on, and
`effects_compileExpr_of_width`, the form that the other files use, for an expression of width at
most F.

The proof is an induction on e; in each case the instructions are run one after the other.  A
constant is built from its binary digits (`effects_digitsCode`).  For an operation, the value of the
left side waits in T_k while the right side is evaluated into T_{k+1}, which does not touch T_k.
-/

public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

variable {W : ℕ} {F : ℕ}

/-- Every expression uses at least one temporary. -/
private theorem _root_.Light.Expr.height_pos (e : Expr) : 0 < e.height := by
  induction e with
  | const n => simp [Expr.height]
  | var x => simp [Expr.height]
  | op o a b iha _ => exact lt_of_lt_of_le iha (le_max_left _ _)
  | load a ih => exact ih

/-- The temporary that receives the value of an expression is one of those that its code may
change. -/
private theorem cT_mem_temps_of_height (e : Expr) {k : ℕ} (hT : k + e.height ≤ 2 * F + 1) :
    cT k ∈ Temps k F := by
  have := e.height_pos
  (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
          Light.Compiler.Scratch, Light.Compiler.Writable,
          Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
          Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
          Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
          Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
          Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
          Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
          or_false] <;>
        intros <;>
      omega)

/-! ## Constants -/

private theorem straight_digitsCode (c : ℤ) : ∀ L : List ℕ, ∀ i ∈ digitsCode c L, Straight i
  | [] => by simp [digitsCode, Straight]
  | d :: L => by
    have := straight_digitsCode c L
    by_cases hd : d = 0 <;> simpa [digitsCode, hd, Straight, or_imp, forall_and] using this

/-- The code for a constant: the cell c receives the number with the given binary digits, and
nothing else changes. -/
private theorem effects_digitsCode {c : ℤ} (hc : cONE ≠ c) (L : List ℕ) (hL : ∀ d ∈ L, d < 2)
    (m : ℤ → BitVec W) (hone : m cONE = wd W 1) :
    effects (digitsCode c L) m c = wd W (Nat.ofDigits 2 L : ℕ) ∧
      AgreeOutside {c} m (effects (digitsCode c L) m) := by
  induction L with
  | nil =>
    -- c := c - c
    rw [digitsCode, effects_cons, effects_nil,
      effect_sub c (wd_toInt (m c)).symm (wd_toInt (m c)).symm, sub_self]
    exact ⟨by simp, (AgreeOutside.refl _ m).update (Set.mem_singleton c) _⟩
  | cons d L ih =>
    obtain ⟨val, A⟩ := ih fun x hx => hL x (by simp [hx])
    -- c := c + c
    rw [digitsCode, effects_append, effects_append, effects_cons, effects_nil, effect_add c val val]
    have hd : d = 0 ∨ d = 1 := by have := hL d (by simp); omega
    obtain rfl | rfl := hd
    · refine ⟨?_, A.update (Set.mem_singleton c) _⟩
      rw [if_pos rfl, effects_nil, Function.update_self, Nat.ofDigits_cons]
      congr 1
      push_cast
      ring
    · -- c := c + 1
      rw [if_neg one_ne_zero, effects_cons, effects_nil, effect_add c (Function.update_self _ _ _)
        ((Function.update_of_ne hc _ _).trans (A.read hc hone))]
      refine ⟨?_, (A.update (Set.mem_singleton c) _).update (Set.mem_singleton c) _⟩
      rw [Function.update_self, Nat.ofDigits_cons]
      congr 1
      push_cast
      ring

/-! ## Expressions -/

private theorem straight_instr (o : Op) (i j k : ℤ) : Straight (o.instr i j k) := by
  cases o <;> trivial

/-- The code of an expression only changes the memory. -/
theorem straight_compileExpr : ∀ (e : Expr) (k : ℕ), ∀ i ∈ compileExpr e k, Straight i
  | .const _, _ => straight_digitsCode _ _
  | .var _, _ => by simp [compileExpr, Straight]
  | .op o a b, k => List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨straight_compileExpr a k, straight_compileExpr b (k + 1)⟩, by simp [straight_instr]⟩
  | .load a, k => List.forall_mem_append.2 ⟨straight_compileExpr a k, by simp [Straight]⟩

/-- The instruction of an operation, on cells that hold known numbers. -/
private theorem effect_instr (o : Op) {m : ℤ → BitVec W} {j k a b : ℤ} (i : ℤ) (hj : m j = wd W a)
    (hk : m k = wd W b) : effect (o.instr i j k) m = Function.update m i (wd W (o.eval a b)) := by
  cases o
  exacts [effect_add i hj hk, effect_sub i hj hk, effect_mul i hj hk]

variable {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W}

/-- The code of an expression leaves its value in T_k and changes nothing but ADDR and the
temporaries from T_k on. -/
private theorem effects_compileExpr (I : Framed Z σ q m) (e : Expr) (k : ℕ) (hvars : e.vars ≤ Z.F)
    (hs : e.Safe Z.lim σ) (hT : k + e.height ≤ 2 * Z.F + 1) :
    effects (compileExpr e k) m (cT k) = wd W (e.val σ) ∧
      AgreeOutside (Temps k Z.F) m (effects (compileExpr e k) m) := by
  induction e generalizing k m with
  | const n =>
    have hk := cT_mem_temps_of_height _ hT
    obtain ⟨val, A⟩ := effects_digitsCode (c := cT k) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                      Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                      Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                      Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                      Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                      Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                      Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                      Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                      Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                      Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                      Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                      or_false] <;>
                                                                    intros <;>
                                                                  omega)) (Nat.digits 2 n)
      (fun d hd => Nat.digits_lt_base (by norm_num) hd) m I.rel.one
    rw [Nat.ofDigits_digits] at val
    exact ⟨val, A.mono (Set.singleton_subset_iff.2 hk)⟩
  | var x =>
    have hk := cT_mem_temps_of_height _ hT
    have hx : x < Z.F := hvars
    have hN := Z.offsets_le
    have hQ := I.high
    -- ADDR := FP - 2 x; T_k := the cell at ADDR
    rw [compileExpr, effects_cons, effects_cons, effects_nil,
      effect_sub cADDR I.rel.fp (I.rel.pool (2 * x) (by omega)), cStack_sub,
      effect_load (cT k) (Function.update_self _ _ _) (Z.inRange_stack (by omega))]
    refine ⟨?_, ((AgreeOutside.refl _ m).update (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                              Light.Compiler.Scratch, Light.Compiler.Writable,
                                                              Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                              Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                              Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                              Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                              Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                              Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                              Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                              Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                              Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                              or_false] <;>
                                                            intros <;>
                                                          omega)) _).update hk _⟩
    rw [Function.update_self, Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                or_false] <;>
                                                              intros <;>
                                                            omega)), I.rel.loc x hx, Expr.val]
  | op o a b iha ihb =>
    have hk := cT_mem_temps_of_height _ hT
    have hha : a.height ≤ (Expr.op o a b).height := le_max_left _ _
    have hhb : b.height + 1 ≤ (Expr.op o a b).height := le_max_right _ _
    obtain ⟨hwa, hwb⟩ := Expr.vars_op_le_iff.1 hvars
    obtain ⟨hsa, hsb, -⟩ := hs
    obtain ⟨va, Aa⟩ := iha I k hwa hsa (by omega)
    obtain ⟨vb, Ab⟩ := ihb (I.same (Aa.mono temps_subset_scratch)) (k + 1) hwb hsb (by omega)
    -- T_k := T_k o T_{k+1}
    rw [compileExpr, effects_append, effects_append, effects_cons, effects_nil,
      effect_instr o (cT k) (Ab.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                 Light.Compiler.Scratch, Light.Compiler.Writable,
                                                 Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                 Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                 Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                 Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                 Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                 Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                 Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                 Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                 Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                 or_false] <;>
                                               intros <;>
                                             omega)) va) vb]
    exact ⟨Function.update_self _ _ _,
      (Aa.trans (Ab.mono (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                     Light.Compiler.Scratch, Light.Compiler.Writable,
                                     Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                     Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                     Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                     Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                     Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                     Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                     Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                     Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                     Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                     or_false] <;>
                                   intros <;>
                                 omega)))).update hk _⟩
  | load a ih =>
    have hk := cT_mem_temps_of_height _ hT
    obtain ⟨hsa, haddr⟩ := hs
    obtain ⟨va, Aa⟩ := ih I k hvars hsa hT
    -- the address is not negative, so it is neither ADDR nor a temporary
    have hnonneg : 0 ≤ a.val σ := haddr.1
    -- T_k := the cell at T_k
    rw [compileExpr, effects_append, effects_cons, effects_nil,
      effect_load (cT k) va (Z.inRange_addr haddr), Aa.cell (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                        Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                        Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                        Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                        Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                        Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                        Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                        Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                        Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                        Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                        Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                        or_false] <;>
                                                                      intros <;>
                                                                    omega)), I.rel.read haddr]
    exact ⟨Function.update_self _ _ _, Aa.update hk _⟩

/-- The code of an expression of width at most F, when there are F temporaries from T_k on, leaves
its value in T_k and changes nothing but ADDR and the temporaries from T_k on. -/
theorem effects_compileExpr_of_width (I : Framed Z σ q m) (e : Expr) (k : ℕ) (hw : e.width ≤ Z.F)
    (hs : e.Safe Z.lim σ) (hk : k ≤ Z.F + 1) :
    effects (compileExpr e k) m (cT k) = wd W (e.val σ) ∧
      AgreeOutside (Temps k Z.F) m (effects (compileExpr e k) m) :=
  effects_compileExpr I e k (Expr.width_le_iff.1 hw).1 hs
    (by have := (Expr.width_le_iff.1 hw).2; omega)

end Light.Compiler

end
end

section


/-!
# Lists: entries with a default, blocks, sums, counting, sorted lists

General facts about lists. Arrays are lists here, and entry `i` of a list is `l.getD i d`. The
sections:

* Entries with a default: `getD` of a list that was appended to, cut, tabulated, mapped or changed
  in one place.
* Blocks: `(List.range n).flatMap f` puts the blocks `f 0, …, f (n - 1)` one after the other. Where
  an entry of a block stands, for blocks of any lengths and for blocks of one length.
* Sums: partial sums, the triangle inequality, and the sum over a list that enumerates the image of
  a finite set.
* A running minimum.
* Counting: how often a value occurs among the first entries of a list, or among the values of a
  function on `Fin n`; the list of the `j < n` with a property.
* Sorted lists: what `dropWhile` and `takeWhile` leave of a strictly increasing list; first
  occurrences in a weakly increasing list.
* Two notions of this project: `AbsLe l U` says that all members of `l` have absolute value at most
  `U`, and `sumLists` is the entrywise sum of lists of one length.
-/

@[expose] public section

namespace List

variable {α β : Type*}

/-! ## Entries with a default -/

/-- What holds for the default and for every member of a list holds for every `getD`. -/
theorem getD_of_forall_mem {p : α → Prop} {l : List α} {d : α} (hd : p d) (h : ∀ x ∈ l, p x)
    (i : ℕ) : p (l.getD i d) := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem l d hi]
    exact h _ (List.getElem_mem hi)
  · rwa [List.getD_eq_default l d hi]























































/-! ## Blocks one after the other -/











































































/-! ## Sums -/









































section

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]














end



































/-! ## A running minimum -/
























/-! ## Counting -/












































































/-! ## Sorted lists -/

section Sorted

variable [LinearOrder α]








































end Sorted

end List

namespace ThreeSumApsp

variable {α β : Type*}

/-! ## Lists of integers that are bounded in absolute value -/














/-- A bound on the absolute values of all members bounds every `getD` with default `0`. -/
theorem AbsLe.abs_getD_le {l : List ℤ} {U : ℤ} (hU : 0 ≤ U) (h : AbsLe l U) (i : ℕ) :
    |l.getD i 0| ≤ U :=
  List.getD_of_forall_mem (p := fun x => |x| ≤ U) (by rwa [abs_zero]) h i

/-! ## The entrywise sum of lists -/






















end ThreeSumApsp

end
end

section


/-!
# Runs stay within their limits

Facts about the semantics of the light language; none of them mentions the compiler.  A state is
bounded if every variable and every cell holds a number of absolute value at most `lim.word`.

* The value of a safe expression in a bounded state is such a number (`Expr.abs_val_le`).
* A run that starts in a bounded state ends in one (`Exec.bounded`): induction on the run.  An
  assignment and a store write the value of a safe expression; a call starts in a frame that holds
  the values of safe expressions and zeros (`bounded_callFrame`, a case of `bounded_frame`).
* A run does not change the cells from `lim.space` on (`Exec.mem_outside`).

The compiler's proof needs the first two because a word of the machine stands for a number only as
long as the number is in the range of words, and the third because its end theorem speaks of all
cells of the memory, also of those that the run may not touch.
-/

public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}








/-- The value of a safe expression in a bounded state fits in a word. -/
theorem Expr.abs_val_le {σ : State} (hσ : σ.Bounded lim) :
    ∀ e : Expr, e.Safe lim σ → |e.val σ| ≤ lim.word
  | .const n, h => by
    rw [Expr.val, abs_of_nonneg (Int.natCast_nonneg n)]
    exact h
  | .var x, _ => hσ.1 x
  | .op _ _ _, h => h.2.2
  | .load _, _ => hσ.2 _

/-- A frame that holds words, over a memory that holds words, is a bounded state. -/
theorem bounded_frame {args : List ℤ} {μ : ℕ → ℤ} (hargs : ∀ v ∈ args, |v| ≤ lim.word)
    (hμ : ∀ a, |μ a| ≤ lim.word) : State.Bounded lim ⟨frame args, μ⟩ :=
  ⟨ThreeSumApsp.AbsLe.abs_getD_le ((abs_nonneg _).trans (hμ 0)) hargs, hμ⟩

/-- The state in which a procedure starts is bounded, if the state of the caller is bounded and the
arguments of the call are safe. -/
theorem bounded_callFrame {σ : State} (hσ : σ.Bounded lim) (args : List Expr)
    (ha : ∀ e ∈ args, e.Safe lim σ) : State.Bounded lim ⟨frame (args.map (·.val σ)), σ.mem⟩ := by
  refine bounded_frame (fun v hv => ?_) hσ.2
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
  exact Expr.abs_val_le hσ e (ha e he)

































end Light

end
end

section


/-!
# The compiler is correct on tests

The code of a test goes on to the next position if the test holds and jumps to a given position if
it does not, in at most as many steps as it has instructions, and it changes scratch cells only.
This behaviour is called `Decides`, and `decides_compileCond` proves it.

Both tests first evaluate a into T₀ and b into T₁ (`steps_pair`, which also serves the statement
that stores into the memory).  For a < b the code forms D = b - a - 1 and leaves if D < 0
(`decides_lt`).  For a = b it forms D = a - b and leaves if D < 0, then forms -D and leaves if that
is negative (`decides_eq`).  No difference overflows, because words hold twice the largest value and
one more (`inRange_sub`).
-/

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr)

variable {W : ℕ} {Z : Sizes W} {code rest : List Instr} {σ : State} {q pos l : ℕ}
  {m : ℤ → BitVec W} {a b : Expr}

/-! ## Two expressions -/

/-- What follows the code of two expressions. -/
theorem codeAt_after_pair (hcode : CodeAt code pos (compileExpr a 0 ++ compileExpr b 1 ++ rest)) :
    CodeAt code (pos + (a.size + b.size)) rest :=
  hcode.right.cast_pos (by rw [List.length_append, length_compileExpr, length_compileExpr])

/-- The code of two expressions, one after the other, leaves their values in T₀ and T₁ and changes
scratch cells only. -/
theorem steps_pair (I : Framed Z σ q m)
    (hcode : CodeAt code pos (compileExpr a 0 ++ compileExpr b 1 ++ rest)) (hwa : a.width ≤ Z.F)
    (hwb : b.width ≤ Z.F) (hsa : a.Safe Z.lim σ) (hsb : b.Safe Z.lim σ) :
    ∃ m', Steps code (a.size + b.size) ⟨pos, m⟩ ⟨pos + (a.size + b.size), m'⟩ ∧
      m' (cT 0) = wd W (a.val σ) ∧ m' (cT 1) = wd W (b.val σ) ∧
      AgreeOutside (Scratch Z.F) m m' := by
  obtain ⟨va, Aa⟩ := effects_compileExpr_of_width I a 0 hwa hsa (by omega)
  have Aa' := Aa.mono temps_subset_scratch
  obtain ⟨vb, Ab⟩ := effects_compileExpr_of_width (I.same Aa') b 1 hwb hsb (by omega)
  have run := steps_straight _ pos m hcode.left
    (List.forall_mem_append.2 ⟨straight_compileExpr a 0, straight_compileExpr b 1⟩)
  rw [List.length_append, length_compileExpr, length_compileExpr, effects_append] at run
  exact ⟨_, run, Ab.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                       Light.Compiler.Scratch, Light.Compiler.Writable,
                                       Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                       Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                       Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                       Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                       Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                       Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                       Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                       Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                       Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                       or_false] <;>
                                     intros <;>
                                   omega)) va, vb, Aa'.trans (Ab.mono temps_subset_scratch)⟩

/-! ## Tests -/








/-- The test holds. -/
theorem Decides.of_holds {F size : ℕ} {p : Prop} (h : Decides code F pos size l m p) (hp : p) :
    ∃ (m' : ℤ → BitVec W) (n : ℕ), n ≤ size ∧ AgreeOutside (Scratch F) m m' ∧
      Steps code n ⟨pos, m⟩ ⟨pos + size, m'⟩ :=
  let ⟨m', n, le, A, run, _⟩ := h
  ⟨m', n, le, A, run hp⟩

/-- The test fails. -/
theorem Decides.of_fails {F size : ℕ} {p : Prop} (h : Decides code F pos size l m p) (hp : ¬ p) :
    ∃ (m' : ℤ → BitVec W) (n : ℕ), n ≤ size ∧ AgreeOutside (Scratch F) m m' ∧
      Steps code n ⟨pos, m⟩ ⟨l, m'⟩ :=
  let ⟨m', n, le, A, _, run⟩ := h
  ⟨m', n, le, A, run hp⟩

/-- No overflow: the difference of two values fits in a word, and so does one less. -/
private theorem inRange_sub (Z : Sizes W) {x y : ℤ} (hx : |x| ≤ Z.lim.word)
    (hy : |y| ≤ Z.lim.word) : InRange W (x - y) ∧ InRange W (x - y - 1) := by
  obtain ⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩ := And.intro (abs_le.1 hx) (abs_le.1 hy)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [Z.fits.word]

/-- The test a < b. -/
private theorem decides_lt (I : Framed Z σ q m) (hσ : σ.Bounded Z.lim)
    (hcode : CodeAt code pos (compileCond (.lt a b) l)) (hw : (Cond.lt a b).width ≤ Z.F)
    (hs : (Cond.lt a b).Safe Z.lim σ) :
    Decides code Z.F pos (Cond.lt a b).size l m (a.val σ < b.val σ) := by
  obtain ⟨hwa, hwb⟩ := Cond.width_lt_le_iff.1 hw
  obtain ⟨hsa, hsb⟩ := hs
  obtain ⟨m₁, run₁, va, vb, A₁⟩ := steps_pair I hcode hwa hwb hsa hsb
  have restCode := codeAt_after_pair hcode
  -- D := b - a
  have run₂ := run₁.trans (steps_sub restCode vb va)
  -- D := D - 1
  have run₃ := run₂.trans (steps_sub restCode.tail (Function.update_self _ _ _)
    (by ((repeat
              (first
                | rw [Function.update_self]
                |
                  rw [Function.update_of_ne
                      (by
                        (simp only [Set.subset_def, Set.mem_compl_iff,
                                Light.Compiler.Constants, Light.Compiler.Scratch,
                                Light.Compiler.Writable, Light.Compiler.MainFrame,
                                Set.mem_union, Set.mem_insert_iff,
                                Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                Light.Compiler.mem_temps_iff,
                                Light.Compiler.mem_stack_iff,
                                Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                Light.Compiler.cONE, Light.Compiler.cZERO,
                                Light.Compiler.cNEG, Light.Compiler.cFP,
                                Light.Compiler.cADDR, Light.Compiler.cRET,
                                Light.Compiler.cRR, Light.Compiler.cNFP,
                                Light.Compiler.cD, Light.Compiler.cT,
                                Light.Compiler.cPool, Light.Compiler.cStack,
                                Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                false_or, or_false] <;>
                              intros <;>
                            omega))]));
          (exact (I.rel.same A₁).one))))
  -- leave if D < 0
  have run₄ := run₃.trans (steps_bltz restCode.tail.tail (Function.update_self _ _ _)
    (inRange_sub Z (Expr.abs_val_le hσ b hsb) (Expr.abs_val_le hσ a hsa)).2)
  exact ⟨_, _, by rw [Cond.size], (A₁.update (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                             Light.Compiler.Scratch, Light.Compiler.Writable,
                                                             Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                             Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                             Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                             Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                             Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                             Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                             Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                             Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                             Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                             or_false] <;>
                                                           intros <;>
                                                         omega)) _).update (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                       Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                       Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                       Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                       Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                       Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                       Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                       Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                       Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                       Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                       Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                       or_false] <;>
                                                                                     intros <;>
                                                                                   omega)) _,
    run₄.branch (by omega) (by rw [Cond.size]; omega)⟩

/-- The test a = b. -/
private theorem decides_eq (I : Framed Z σ q m) (hσ : σ.Bounded Z.lim)
    (hcode : CodeAt code pos (compileCond (.eq a b) l)) (hw : (Cond.eq a b).width ≤ Z.F)
    (hs : (Cond.eq a b).Safe Z.lim σ) :
    Decides code Z.F pos (Cond.eq a b).size l m (a.val σ = b.val σ) := by
  obtain ⟨hwa, hwb⟩ := Cond.width_eq_le_iff.1 hw
  obtain ⟨hsa, hsb⟩ := hs
  have ha := Expr.abs_val_le hσ a hsa
  have hb := Expr.abs_val_le hσ b hsb
  obtain ⟨m₁, run₁, va, vb, A₁⟩ := steps_pair I hcode hwa hwb hsa hsb
  have restCode := codeAt_after_pair hcode
  -- D := a - b
  have run₂ := run₁.trans (steps_sub restCode va vb)
  have A₂ := A₁.update (a := cD) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                 Light.Compiler.Scratch, Light.Compiler.Writable,
                                                 Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                 Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                 Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                 Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                 Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                 Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                 Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                 Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                 Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                 or_false] <;>
                                               intros <;>
                                             omega)) (wd W (a.val σ - b.val σ))
  -- leave if D < 0
  have run₃ := run₂.trans (steps_bltz restCode.tail (Function.update_self _ _ _)
    (inRange_sub Z ha hb).1)
  by_cases hlt : a.val σ - b.val σ < 0
  · rw [if_pos hlt] at run₃
    exact ⟨_, _, by rw [Cond.size]; omega, A₂, fun h => absurd h (by omega), fun _ => run₃⟩
  rw [if_neg hlt] at run₃
  -- D := 0 - D
  have run₄ := run₃.trans (steps_sub restCode.tail.tail
    (by ((repeat
              (first
                | rw [Function.update_self]
                |
                  rw [Function.update_of_ne
                      (by
                        (simp only [Set.subset_def, Set.mem_compl_iff,
                                Light.Compiler.Constants, Light.Compiler.Scratch,
                                Light.Compiler.Writable, Light.Compiler.MainFrame,
                                Set.mem_union, Set.mem_insert_iff,
                                Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                Light.Compiler.mem_temps_iff,
                                Light.Compiler.mem_stack_iff,
                                Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                Light.Compiler.cONE, Light.Compiler.cZERO,
                                Light.Compiler.cNEG, Light.Compiler.cFP,
                                Light.Compiler.cADDR, Light.Compiler.cRET,
                                Light.Compiler.cRR, Light.Compiler.cNFP,
                                Light.Compiler.cD, Light.Compiler.cT,
                                Light.Compiler.cPool, Light.Compiler.cStack,
                                Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                false_or, or_false] <;>
                              intros <;>
                            omega))]));
          (exact (I.rel.same A₁).zero)))
    (Function.update_self _ _ _))
  rw [zero_sub, neg_sub] at run₄
  -- leave if D < 0
  have run₅ := run₄.trans (steps_bltz restCode.tail.tail.tail (Function.update_self _ _ _)
    (inRange_sub Z hb ha).1)
  exact ⟨_, _, by rw [Cond.size], A₂.update (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                            Light.Compiler.Scratch, Light.Compiler.Writable,
                                                            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                            or_false] <;>
                                                          intros <;>
                                                        omega)) _,
    run₅.branch (by omega) (by rw [Cond.size]; omega)⟩

/-- The code of a test decides the test. -/
theorem decides_compileCond (I : Framed Z σ q m) (hσ : σ.Bounded Z.lim) (c : Cond)
    (hcode : CodeAt code pos (compileCond c l)) (hw : c.width ≤ Z.F) (hs : c.Safe Z.lim σ) :
    Decides code Z.F pos c.size l m (c.Holds σ) := by
  cases c with
  | lt a b => exact decides_lt I hσ hcode hw hs
  | eq a b => exact decides_eq I hσ hcode hw hs

end Light.Compiler

end
end

section


/-!
# Pieces of a call: the arguments and the new frame

A call first evaluates its arguments into T₀, T₁, … (`effects_argsCode`).  Then it sets up the frame
of the procedure, F + 1 stack cells further on (`effects_newFrame`): NFP receives the new frame
pointer, the local variables of the new frame receive the arguments and zeros
(`effects_frameInit`), the stack cell before the new frame receives the position to return to, and
FP moves to the new frame.  After that the memory represents the state in which the procedure
starts.
-/

public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

variable {W : ℕ} {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W}

/-! ## The arguments -/

/-- The code of the arguments only changes the memory. -/
theorem straight_argsCode : ∀ (es : List Expr) (k : ℕ), ∀ i ∈ argsCode es k, Straight i
  | [], _ => by simp [argsCode]
  | e :: es, k => List.forall_mem_append.2 ⟨straight_compileExpr e k, straight_argsCode es (k + 1)⟩

/-- The code of the arguments leaves their values in T_k, T_{k+1}, … and changes nothing but ADDR
and the temporaries from T_k on. -/
theorem effects_argsCode (I : Framed Z σ q m) (es : List Expr) (k : ℕ)
    (hw : ∀ e ∈ es, e.width ≤ Z.F) (hs : ∀ e ∈ es, e.Safe Z.lim σ)
    (hk : k + es.length ≤ Z.F + 1) :
    (∀ i < es.length,
        effects (argsCode es k) m (cT (k + i)) = wd W (frame (es.map (·.val σ)) i)) ∧
      AgreeOutside (Temps k Z.F) m (effects (argsCode es k) m) := by
  induction es generalizing k m with
  | nil => exact ⟨fun i h => absurd h (by simp), AgreeOutside.refl _ m⟩
  | cons e es ih =>
    obtain ⟨hwe, hwes⟩ := List.forall_mem_cons.1 hw
    obtain ⟨hse, hses⟩ := List.forall_mem_cons.1 hs
    rw [List.length_cons] at hk
    obtain ⟨ve, Ae⟩ := effects_compileExpr_of_width I e k hwe hse (by omega)
    obtain ⟨ves, Aes⟩ := ih (I.same (Ae.mono temps_subset_scratch)) (k + 1) hwes hses (by omega)
    rw [argsCode, effects_append]
    refine ⟨fun i hi => ?_, Ae.trans (Aes.mono (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                             Light.Compiler.Scratch, Light.Compiler.Writable,
                                                             Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                             Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                             Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                             Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                             Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                             Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                             Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                             Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                             Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                             or_false] <;>
                                                           intros <;>
                                                         omega)))⟩
    cases i with
    | zero => exact Aes.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                         Light.Compiler.Scratch, Light.Compiler.Writable,
                                         Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                         Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                         Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                         Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                         Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                         Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                         Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                         Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                         Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                         or_false] <;>
                                       intros <;>
                                     omega)) ve
    | succ i =>
      rw [show k + (i + 1) = k + 1 + i by omega]
      exact ves i (by simpa using hi)

/-! ## The new frame -/

/-- The code for one more local variable. -/
private theorem frameInit_succ (F' n : ℕ) : frameInit (F' + 1) n = frameInit F' n ++
    [.sub cADDR cNFP (cPool (2 * F')), .store cADDR (if F' < n then cT F' else cZERO)] := by
  simp [frameInit, List.range_succ, List.flatMap_append]

private theorem straight_frameInit (n : ℕ) : ∀ F' : ℕ, ∀ i ∈ frameInit F' n, Straight i
  | 0 => by simp [frameInit]
  | F' + 1 => by
    rw [frameInit_succ]
    exact List.forall_mem_append.2 ⟨straight_frameInit n F', by simp [Straight]⟩

/-- The code that fills the first F' local variables of the new frame at q': the first n from the
temporaries, the others with 0.  It changes nothing but ADDR and stack cells from q' on. -/
private theorem effects_frameInit (Z : Sizes W) (n q' F' : ℕ) (m : ℤ → BitVec W)
    (hNFP : m cNFP = wd W (cStack q'))
    (hpool : ∀ i < F', m (cPool (2 * i)) = wd W ((2 * i : ℕ) : ℤ)) (hQ : q' + F' ≤ Z.Q) :
    (∀ i < F',
        effects (frameInit F' n) m (cStack (q' + i)) = if i < n then m (cT i) else m cZERO) ∧
      AgreeOutside (insert cADDR (Stack q' Z.Q)) m (effects (frameInit F' n) m) := by
  induction F' with
  | zero => exact ⟨fun i h => absurd h (by omega), AgreeOutside.refl _ m⟩
  | succ F' ih =>
    obtain ⟨val, A⟩ := ih (fun i hi => hpool i (by omega)) (by omega)
    -- ADDR := NFP - 2 F'; the cell at ADDR := T_{F'} or 0
    rw [frameInit_succ, effects_append, effects_cons, effects_cons, effects_nil,
      effect_sub cADDR (A.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                           Light.Compiler.Scratch, Light.Compiler.Writable,
                                           Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                           Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                           Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                           Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                           Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                           Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                           Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                           Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                           Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                           or_false] <;>
                                         intros <;>
                                       omega)) hNFP) (A.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                         Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                         Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                         Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                         Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                         Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                         Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                         Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                         Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                         Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                         Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                         or_false] <;>
                                                                       intros <;>
                                                                     omega)) (hpool F' (by omega))),
      cStack_sub, effect_store _ (Function.update_self _ _ _) (Z.inRange_stack (by omega))]
    refine ⟨fun i hi => ?_, (A.update (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                    or_false] <;>
                                                  intros <;>
                                                omega)) _).update (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                              Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                              Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                              Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                              Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                              Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                              Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                              Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                              Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                              Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                              Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                              or_false] <;>
                                                                            intros <;>
                                                                          omega)) _⟩
    obtain rfl | hne := eq_or_ne i F'
    · rw [Function.update_self]
      split_ifs <;> rw [Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                          Light.Compiler.Scratch, Light.Compiler.Writable,
                                                          Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                          Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                          Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                          Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                          Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                          Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                          Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                          or_false] <;>
                                                        intros <;>
                                                      omega)), A.cell (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                  Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                  Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                  Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                  Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                  Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                  Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                  Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                  Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                  Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                  Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                  or_false] <;>
                                                                                intros <;>
                                                                              omega))]
    · ((repeat
             (first
               | rw [Function.update_self]
               |
                 rw [Function.update_of_ne
                     (by
                       (simp only [Set.subset_def, Set.mem_compl_iff,
                               Light.Compiler.Constants, Light.Compiler.Scratch,
                               Light.Compiler.Writable, Light.Compiler.MainFrame,
                               Set.mem_union, Set.mem_insert_iff,
                               Set.mem_singleton_iff, Set.mem_ofPred_eq,
                               Light.Compiler.mem_temps_iff,
                               Light.Compiler.mem_stack_iff,
                               Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                               Light.Compiler.cARG2, Light.Compiler.cRESULT,
                               Light.Compiler.cONE, Light.Compiler.cZERO,
                               Light.Compiler.cNEG, Light.Compiler.cFP,
                               Light.Compiler.cADDR, Light.Compiler.cRET,
                               Light.Compiler.cRR, Light.Compiler.cNFP,
                               Light.Compiler.cD, Light.Compiler.cT,
                               Light.Compiler.cPool, Light.Compiler.cStack,
                               Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                               false_or, or_false] <;>
                             intros <;>
                           omega))]));
         (exact val i (by omega)))

/-- The code of the new frame only changes the memory. -/
theorem straight_newFrame (F n ret : ℕ) : ∀ i ∈ newFrame F n ret, Straight i :=
  List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨by simp [Straight], straight_frameInit n F⟩,
    by simp [Straight]⟩

/-- The new frame.  If T₀, T₁, … hold the values of the arguments, then afterwards the memory
represents the state in which the procedure starts, in the frame q + F + 1, and the stack cell
before that frame holds the position to return to.  Of the stack, only cells from q + F on have
changed. -/
theorem effects_newFrame (I : Framed Z σ q m) (hQ : q + Z.F + 1 + Z.F ≤ Z.Q) (args : List Expr)
    (hargs : ∀ i < args.length, m (cT i) = wd W (frame (args.map (·.val σ)) i)) {ret : ℕ}
    (hret : ret ≤ Z.disp) :
    Rel Z ⟨frame (args.map (·.val σ)), σ.mem⟩ (q + Z.F + 1)
        (effects (newFrame Z.F args.length ret) m) ∧
      effects (newFrame Z.F args.length ret) m (cStack (q + Z.F)) = wd W ret ∧
      AgreeOutside (Writable Z (q + Z.F)) m (effects (newFrame Z.F args.length ret) m) := by
  have R := I.rel
  have hq := I.low
  have hN := Z.offsets_le
  simp only [newFrame, effects_append, effects_cons, effects_nil]
  -- NFP := FP - 2 (F + 1).  Up to the last instruction, only scratch cells and the stack beyond the
  -- frame q change, so the memory goes on representing σ in the frame q.
  rw [effect_sub cNFP R.fp (R.pool _ hN), cStack_sub, ← Nat.add_assoc]
  have A₁ := (AgreeOutside.refl (Scratch Z.F ∪ Stack (q + Z.F) Z.Q) m).update (a := cNFP) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                                          Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                                          Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                                          Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                                          Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                                          Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                                          Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                                          Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                                          Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                                          or_false] <;>
                                                                                                        intros <;>
                                                                                                      omega))
    (wd W (cStack (q + Z.F + 1)))
  -- the local variables of the new frame
  obtain ⟨val, A⟩ := effects_frameInit Z args.length (q + Z.F + 1) Z.F _
    (Function.update_self cNFP _ m) (fun i hi => (R.beyond hq A₁).pool _ (by omega)) hQ
  generalize effects (frameInit Z.F args.length) _ = m₂ at val A ⊢
  have hNFP : m₂ cNFP = wd W (cStack (q + Z.F + 1)) :=
    A.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                       Light.Compiler.Scratch, Light.Compiler.Writable,
                       Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                       Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                       Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                       Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                       Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                       Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                       Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                       Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                       Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                       or_false] <;>
                     intros <;>
                   omega)) (Function.update_self _ _ _)
  have A₂ := A₁.trans (A.mono (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                              Light.Compiler.Scratch, Light.Compiler.Writable,
                                              Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                              Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                              Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                              Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                              Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                              Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                              Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                              Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                              Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                              or_false] <;>
                                            intros <;>
                                          omega)))
  -- ADDR := NFP + 2
  rw [effect_add cADDR hNFP ((R.beyond hq A₂).pool 2 (by omega)), cStack_succ_add]
  have A₃ := A₂.update (a := cADDR) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                    or_false] <;>
                                                  intros <;>
                                                omega)) (wd W (cStack (q + Z.F)))
  -- the cell at ADDR := ret
  rw [effect_store _ (Function.update_self _ _ _) (Z.inRange_stack (by omega)),
    (R.beyond hq A₃).pool ret hret]
  have A₄ := A₃.update (a := cStack (q + Z.F)) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                               Light.Compiler.Scratch, Light.Compiler.Writable,
                                                               Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                               Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                               Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                               Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                               Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                               Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                               Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                               Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                               Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                               or_false] <;>
                                                             intros <;>
                                                           omega)) (wd W ret)
  have R₄ := R.beyond hq A₄
  -- FP := NFP + 0
  rw [effect_add cFP (by ((repeat
                               (first
                                 | rw [Function.update_self]
                                 |
                                   rw [Function.update_of_ne
                                       (by
                                         (simp only [Set.subset_def, Set.mem_compl_iff,
                                                 Light.Compiler.Constants, Light.Compiler.Scratch,
                                                 Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                 Set.mem_union, Set.mem_insert_iff,
                                                 Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                                 Light.Compiler.mem_temps_iff,
                                                 Light.Compiler.mem_stack_iff,
                                                 Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                                 Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                 Light.Compiler.cONE, Light.Compiler.cZERO,
                                                 Light.Compiler.cNEG, Light.Compiler.cFP,
                                                 Light.Compiler.cADDR, Light.Compiler.cRET,
                                                 Light.Compiler.cRR, Light.Compiler.cNFP,
                                                 Light.Compiler.cD, Light.Compiler.cT,
                                                 Light.Compiler.cPool, Light.Compiler.cStack,
                                                 Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                                 false_or, or_false] <;>
                                               intros <;>
                                             omega))]));
                           (exact hNFP))) R₄.zero, add_zero]
  refine ⟨?_, by repeat
                     (first
                       | rw [Function.update_self]
                       |
                         rw [Function.update_of_ne
                             (by
                               (simp only [Set.subset_def, Set.mem_compl_iff,
                                       Light.Compiler.Constants, Light.Compiler.Scratch,
                                       Light.Compiler.Writable, Light.Compiler.MainFrame,
                                       Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                                       Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                       Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                       Light.Compiler.cARG1, Light.Compiler.cARG2,
                                       Light.Compiler.cRESULT, Light.Compiler.cONE,
                                       Light.Compiler.cZERO, Light.Compiler.cNEG,
                                       Light.Compiler.cFP, Light.Compiler.cADDR,
                                       Light.Compiler.cRET, Light.Compiler.cRR,
                                       Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                                       Light.Compiler.cPool, Light.Compiler.cStack,
                                       Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                       or_false] <;>
                                     intros <;>
                                   omega))]),
    (A₄.mono (Set.union_subset scratch_subset_writable stack_subset_writable)).update (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                                    or_false] <;>
                                                                                                  intros <;>
                                                                                                omega)) _⟩
  refine R₄.of_agreeOutside ((AgreeOutside.refl {cFP} _).update rfl _) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                     Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                     Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                     Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                     Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                     Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                     Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                     Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                     Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                     Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                     Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                     or_false] <;>
                                                                                   intros <;>
                                                                                 omega))
    (Function.update_self _ _ _) (fun i hi => ?_)
    fun a ha => (Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                   Light.Compiler.Scratch, Light.Compiler.Writable,
                                                   Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                   Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                   Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                   Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                   Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                   Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                   Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                   Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                   Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                   or_false] <;>
                                                 intros <;>
                                               omega)) _ _).trans (R₄.mem a ha)
  -- local variable i of the new frame: argument i, or 0
  repeat
    (first
      | rw [Function.update_self]
      |
        rw [Function.update_of_ne
            (by
              (simp only [Set.subset_def, Set.mem_compl_iff,
                      Light.Compiler.Constants, Light.Compiler.Scratch,
                      Light.Compiler.Writable, Light.Compiler.MainFrame,
                      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                      Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                      Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                      Light.Compiler.cARG1, Light.Compiler.cARG2,
                      Light.Compiler.cRESULT, Light.Compiler.cONE,
                      Light.Compiler.cZERO, Light.Compiler.cNEG,
                      Light.Compiler.cFP, Light.Compiler.cADDR,
                      Light.Compiler.cRET, Light.Compiler.cRR,
                      Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                      Light.Compiler.cPool, Light.Compiler.cStack,
                      Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                      or_false] <;>
                    intros <;>
                  omega))])
  rw [val i hi]
  split_ifs with h
  · ((repeat
           (first
             | rw [Function.update_self]
             |
               rw [Function.update_of_ne
                   (by
                     (simp only [Set.subset_def, Set.mem_compl_iff,
                             Light.Compiler.Constants, Light.Compiler.Scratch,
                             Light.Compiler.Writable, Light.Compiler.MainFrame,
                             Set.mem_union, Set.mem_insert_iff,
                             Set.mem_singleton_iff, Set.mem_ofPred_eq,
                             Light.Compiler.mem_temps_iff,
                             Light.Compiler.mem_stack_iff,
                             Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                             Light.Compiler.cARG2, Light.Compiler.cRESULT,
                             Light.Compiler.cONE, Light.Compiler.cZERO,
                             Light.Compiler.cNEG, Light.Compiler.cFP,
                             Light.Compiler.cADDR, Light.Compiler.cRET,
                             Light.Compiler.cRR, Light.Compiler.cNFP,
                             Light.Compiler.cD, Light.Compiler.cT,
                             Light.Compiler.cPool, Light.Compiler.cStack,
                             Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                             false_or, or_false] <;>
                           intros <;>
                         omega))]));
       (exact hargs i h))
  · repeat
       (first
         | rw [Function.update_self]
         |
           rw [Function.update_of_ne
               (by
                 (simp only [Set.subset_def, Set.mem_compl_iff,
                         Light.Compiler.Constants, Light.Compiler.Scratch,
                         Light.Compiler.Writable, Light.Compiler.MainFrame,
                         Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                         Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                         Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                         Light.Compiler.cARG1, Light.Compiler.cARG2,
                         Light.Compiler.cRESULT, Light.Compiler.cONE,
                         Light.Compiler.cZERO, Light.Compiler.cNEG,
                         Light.Compiler.cFP, Light.Compiler.cADDR,
                         Light.Compiler.cRET, Light.Compiler.cRR,
                         Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                         Light.Compiler.cPool, Light.Compiler.cStack,
                         Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                         or_false] <;>
                       intros <;>
                     omega))])
    rw [R.zero]
    simp [frame, List.getElem?_eq_none (not_lt.1 h)]

end Light.Compiler

end
end

section


/-!
# The dispatcher

The machine has no indirect jump.  A return loads the position r to return to into the register RR
and jumps to the dispatcher, the code "RR := RR - 1; if RR < 0 go to j" for j = 0, 1, 2, ….  It
arrives at position r after 2 (r + 1) steps and changes no cell but RR (`steps_dispatcher`).

The proof runs one pair of instructions (`steps_dispatcher_pair`) and then counts down: from the
j-th pair on, with k in RR, the machine arrives at position j + k (`steps_dispatcher_from`).
-/

public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr)

variable {W : ℕ} {code : List Instr} {disp n : ℕ}

/-- The dispatcher for one more position. -/
private theorem dispatcher_succ (n : ℕ) :
    dispatcher (n + 1) = dispatcher n ++ [.sub cRR cRR cONE, .bltz cRR n] := by
  simp [dispatcher, List.range_succ, List.flatMap_append]

/-- Two instructions for each position. -/
theorem length_dispatcher (n : ℕ) : (dispatcher n).length = 2 * n := by
  simp [dispatcher, List.length_flatMap, Nat.mul_comm]

/-- A shorter dispatcher is the beginning of a longer one. -/
private theorem dispatcher_prefix {j n : ℕ} (h : j ≤ n) : dispatcher j <+: dispatcher n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (dispatcher_succ n ▸ List.prefix_append _ _)

/-- The two instructions for the position j. -/
private theorem codeAt_dispatcher {j : ℕ} (hcode : CodeAt code disp (dispatcher n)) (hj : j < n) :
    CodeAt code (disp + 2 * j) [.sub cRR cRR cONE, .bltz cRR j] := by
  have upToPairCode : CodeAt code disp (dispatcher j ++ [.sub cRR cRR cONE, .bltz cRR j]) :=
    dispatcher_succ j ▸ (dispatcher_prefix hj).trans hcode
  exact upToPairCode.right.cast_pos (by rw [length_dispatcher])

/-- The two instructions for the position j, when RR holds v: RR goes down by one, and the machine
goes to j if that is negative and to the next pair if not. -/
private theorem steps_dispatcher_pair {j : ℕ} (hcode : CodeAt code disp (dispatcher n))
    (hj : j < n) (m : ℤ → BitVec W) (hone : m cONE = wd W 1) {v : ℤ} (hv : InRange W (v - 1)) :
    Steps code 2 ⟨disp + 2 * j, Function.update m cRR (wd W v)⟩
      ⟨if v - 1 < 0 then j else disp + 2 * (j + 1), Function.update m cRR (wd W (v - 1))⟩ := by
  have pairCode := codeAt_dispatcher hcode hj
  -- RR := RR - 1
  have run₁ := steps_sub pairCode (Function.update_self cRR (wd W v) m)
    (by ((repeat
              (first
                | rw [Function.update_self]
                |
                  rw [Function.update_of_ne
                      (by
                        (simp only [Set.subset_def, Set.mem_compl_iff,
                                Light.Compiler.Constants, Light.Compiler.Scratch,
                                Light.Compiler.Writable, Light.Compiler.MainFrame,
                                Set.mem_union, Set.mem_insert_iff,
                                Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                Light.Compiler.mem_temps_iff,
                                Light.Compiler.mem_stack_iff,
                                Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                Light.Compiler.cONE, Light.Compiler.cZERO,
                                Light.Compiler.cNEG, Light.Compiler.cFP,
                                Light.Compiler.cADDR, Light.Compiler.cRET,
                                Light.Compiler.cRR, Light.Compiler.cNFP,
                                Light.Compiler.cD, Light.Compiler.cT,
                                Light.Compiler.cPool, Light.Compiler.cStack,
                                Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                false_or, or_false] <;>
                              intros <;>
                            omega))]));
          (exact hone)))
  rw [Function.update_idem] at run₁
  -- if RR < 0 go to j
  exact run₁.trans (steps_bltz pairCode.tail (Function.update_self _ _ _) hv)

/-- The dispatcher from its j-th pair of instructions on, when RR holds k: it arrives at position
j + k.  The positions fit in a word (hn). -/
private theorem steps_dispatcher_from (hcode : CodeAt code disp (dispatcher n))
    (hn : 2 * (n : ℤ) < (2 : ℤ) ^ W) (m : ℤ → BitVec W) (hone : m cONE = wd W 1) (k j : ℕ)
    (hjk : j + k < n) :
    Steps code (2 * (k + 1)) ⟨disp + 2 * j, Function.update m cRR (wd W k)⟩
      ⟨j + k, Function.update m cRR (wd W (-1))⟩ := by
  induction k generalizing j with
  | zero =>
    simpa using steps_dispatcher_pair hcode (show j < n by omega) m hone (v := 0)
      (by constructor <;> omega)
  | succ k ih =>
    have run := steps_dispatcher_pair hcode (show j < n by omega) m hone (v := k + 1)
      (by constructor <;> omega)
    rw [if_neg (by omega), add_sub_cancel_right] at run
    rw [Nat.cast_succ]
    -- 2 + 2 (k + 1) steps lead to the position j + 1 + k
    exact ((run.trans (ih (j + 1) (by omega))).cast_count (by ring)).cast_pos (by ring)

/-- From the beginning of the dispatcher, with the position r in RR, the machine arrives at position
r after 2 (r + 1) steps; RR then holds -1, and no other cell has changed.  The positions fit in a
word (hn). -/
theorem steps_dispatcher {r : ℕ} (hcode : CodeAt code disp (dispatcher n)) (hr : r < n)
    (hn : 2 * (n : ℤ) < (2 : ℤ) ^ W) (m : ℤ → BitVec W) (hone : m cONE = wd W 1)
    (hRR : m cRR = wd W r) :
    Steps code (2 * (r + 1)) ⟨disp, m⟩ ⟨r, Function.update m cRR (wd W (-1))⟩ := by
  have := steps_dispatcher_from hcode hn m hone r 0 (by omega)
  rwa [Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← hRR, Function.update_eq_self] at this

end Light.Compiler

end
end

section


/-!
# The code of a whole program

`compileProgram P p0 dec` is the program of the word RAM that runs procedure p0 of the light
program P.  With dec = false it accepts at the end of the run; with dec = true it accepts if the
result of the procedure is positive and rejects if not.  It has five parts:

| position | part |
|---|---|
| 0 | `headCode`: the numbers 1, 0, -1, and a jump to the start-up code |
| `mainPos` | `mainCode`: the outermost statement `mainStmt p0`, then the verdict (`tailCode`) |
| `firstBody` | `bodiesCode`: the bodies of the procedures, each with its return sequence |
| `dispPos` | the dispatcher for the positions below `dispPos` |
| `3 * dispPos` | `startCode`: the pool, the outermost frame, and a jump back to `mainPos` |

The start-up code comes last so that no position in the rest of the code depends on its length.

The number `frameSize` of local variables of every frame is read off the text of P: it is the width
of the text.  The pool holds the numbers up to `dispPos`: every position to return to, and with them
the smaller numbers that the code needs (`two_mul_frameSize_add_le_dispPos`).

The facts proved here are about positions only: each part is where the table says
(`codeAt_headCode`, …, `codeAt_startCode`), and every body is at its entry (`codeAt_bodies`).
-/

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr)

/-! ## The number read off the text -/





/-- The outermost frame has room for the result and the two arguments. -/
theorem three_le_frameSize (P : Program) : 3 ≤ frameSize P := le_max_left _ _





/-! ## The parts of the code -/























































































/-! ## Lengths and positions -/









/-- The outermost statement uses the local variables 0, 1, 2. -/
theorem width_mainStmt (p0 : ℕ) : (mainStmt p0).width = 3 := rfl
























section parts

variable (P : Program) (p0 : ℕ) (dec : Bool)














private theorem length_through_dispatcher :
    (headCode P dec ++ mainCode P p0 dec ++
      bodiesCode (codeLayout P dec) P (firstBody (frameSize P) dec) ++
      dispatcher (dispPos P dec)).length = 3 * dispPos P dec := by
  rw [List.length_append, length_through_bodiesCode, length_dispatcher]
  omega

/-- The first part is at position 0. -/
theorem codeAt_headCode : CodeAt (compileProgram P p0 dec) 0 (headCode P dec) :=
  (codeAt_self _).left.left.left.left

private theorem codeAt_mainCode : CodeAt (compileProgram P p0 dec) mainPos (mainCode P p0 dec) :=
  (codeAt_self _).left.left.left.right

/-- The outermost statement is at `mainPos`. -/
theorem codeAt_mainStmt :
    CodeAt (compileProgram P p0 dec) mainPos
      (compileStmt (codeLayout P dec) (mainStmt p0) mainPos) :=
  (codeAt_mainCode P p0 dec).left

/-- The code for the verdict follows the outermost statement. -/
theorem codeAt_tailCode :
    CodeAt (compileProgram P p0 dec) (tailPos (frameSize P))
      (tailCode dec (tailPos (frameSize P))) :=
  (codeAt_mainCode P p0 dec).right.cast_pos (by
    simp only [length_compileStmt, size_mainStmt, tailPos, codeLayout])












/-- The start-up code follows the dispatcher. -/
theorem codeAt_startCode :
    CodeAt (compileProgram P p0 dec) (3 * dispPos P dec) (startCode P dec) :=
  (codeAt_self _).right.cast_pos (by rw [length_through_dispatcher, Nat.zero_add])

end parts


















end Light.Compiler

end
end

section


/-!
# The compiler is correct on statements: the simulation theorem

A run of a statement of the light language in c steps is matched by a run of its code in at most
stepsPerStep · c steps of the machine (`sim`).

What never changes (the program, its code, the numbers of `Sizes`, and the facts that the code is in
place and that a frame is wide enough for the text) forms the structure `Setting`.  The situation
before the code of a statement runs is `Start`: the code is at pos, and the memory represents the
state in the frame q, with room on the stack for the calls still allowed.  The situation afterwards
is `Finished`: the machine has reached the position after the code, the memory represents the new
state in the same frame, and only cells that the statement may write have changed.  `Simulates` says
that `Start` leads to `Finished`.

The theorem is an induction on the run, with one lemma for each rule of the semantics: `sim_skip`,
`sim_set`, `sim_store`, `sim_seq`, `sim_iteTrue`, `sim_iteFalse`, `sim_whileFalse`,
`sim_whileTrue`, `sim_call`.  Each of them first takes the code of the statement apart (`codeAt_ite`
and its like say where the parts are) and then runs the parts in turn.  A call has four parts.
Enter (`steps_callEnter`): arguments, new frame, position to return to, jump.  The body: the
induction hypothesis.  Leave (`steps_callLeave`): return sequence and dispatcher.  Store the result
in the caller's variable (`steps_setVar`).

In the proofs S is the setting and B the situation at the start; the other letters are as in the
file on the cells.
-/

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr)

/-! ## Where the parts of the code of a statement are -/

section layout

variable {code : List Instr} {G : CodeLayout} {pos x p : ℕ} {e : Expr} {c : Cond} {s t : Stmt}
  {args : List Expr}

/-- The code of e, and the two instructions that store T₀ in x. -/
private theorem codeAt_set (h : CodeAt code pos (compileStmt G (.set x e) pos)) :
    CodeAt code pos (compileExpr e 0) ∧
      CodeAt code (pos + e.size) [.sub cADDR cFP (cPool (2 * x)), .store cADDR (cT 0)] :=
  ⟨h.left, h.right.cast_pos (by rw [length_compileExpr])⟩

/-- The code of s, and the code of t. -/
private theorem codeAt_seq (h : CodeAt code pos (compileStmt G (.seq s t) pos)) :
    CodeAt code pos (compileStmt G s pos) ∧
      CodeAt code (pos + s.size G.F) (compileStmt G t (pos + s.size G.F)) :=
  ⟨h.left, h.right.cast_pos (by rw [length_compileStmt])⟩

/-- The test, the first branch, the jump over the second branch, the second branch. -/
private theorem codeAt_ite (h : CodeAt code pos (compileStmt G (.ite c s t) pos)) :
    CodeAt code pos (compileCond c (pos + c.size + s.size G.F + 1)) ∧
      CodeAt code (pos + c.size) (compileStmt G s (pos + c.size)) ∧
      CodeAt code (pos + c.size + s.size G.F)
        [.bltz cNEG (pos + c.size + s.size G.F + 1 + t.size G.F)] ∧
      CodeAt code (pos + c.size + s.size G.F + 1)
        (compileStmt G t (pos + c.size + s.size G.F + 1)) := by
  rw [compileStmt] at h
  refine ⟨h.left.left.left, h.left.left.right.cast_pos ?_, h.left.right.cast_pos ?_,
    h.right.cast_pos ?_⟩ <;> simp +arith [length_compileCond, length_compileStmt]

/-- The test, the body, the jump back. -/
private theorem codeAt_while (h : CodeAt code pos (compileStmt G (.while c s) pos)) :
    CodeAt code pos (compileCond c (pos + c.size + s.size G.F + 1)) ∧
      CodeAt code (pos + c.size) (compileStmt G s (pos + c.size)) ∧
      CodeAt code (pos + c.size + s.size G.F) [.bltz cNEG pos] := by
  rw [compileStmt] at h
  refine ⟨h.left.left, h.left.right.cast_pos ?_, h.right.cast_pos ?_⟩ <;>
    simp +arith [length_compileCond, length_compileStmt]

/-- The arguments and the new frame, the jump to the procedure, and the two instructions that store
the result. -/
private theorem codeAt_call (h : CodeAt code pos (compileStmt G (.call p args x) pos)) :
    CodeAt code pos (argsCode args 0 ++ newFrame G.F args.length (pos + callSize G.F args)) ∧
      CodeAt code (pos + (argsSize args + (2 * G.F + 4))) [.bltz cNEG (G.entry.getD p 0)] ∧
      CodeAt code (pos + callSize G.F args)
        [.sub cADDR cFP (cPool (2 * x)), .store cADDR cRET] := by
  rw [compileStmt, callCode] at h
  refine ⟨h.left.left, h.left.right.cast_pos ?_, h.right.cast_pos ?_⟩ <;>
    simp +arith [length_argsCode, length_newFrame, callSize]

end layout

/-! ## The setting -/

























/-- At most n machine steps are within the bound for c ≥ 1 steps of the language. -/
private theorem le_stepsPerStep_mul {a c n : ℕ} (h : a ≤ n) (hc : 1 ≤ c) :
    a ≤ stepsPerStep n * c :=
  calc a ≤ stepsPerStep n * 1 := by rw [stepsPerStep]; omega
    _ ≤ stepsPerStep n * c := Nat.mul_le_mul_left _ hc

/-- At most n machine steps, followed by b machine steps that are within the bound for k steps, are
within the bound for c + k steps if c ≥ 1. -/
private theorem add_le_stepsPerStep_mul {a b c k n : ℕ} (h : a ≤ n) (hc : 1 ≤ c)
    (hb : b ≤ stepsPerStep n * k) : a + b ≤ stepsPerStep n * (c + k) :=
  Nat.mul_add _ c k ▸ Nat.add_le_add (le_stepsPerStep_mul h hc) hb

/-- The count for a call whose code is at pos and has size + 2 instructions: size steps to enter, b
for the body, r + 2 (pos + size + 1) to leave, where r is the length of the return sequence, and 2
to store the result.  The cost a of the arguments is not needed. -/
private theorem call_le_stepsPerStep_mul {pos size b r a k n : ℕ} (hpos : pos + (size + 2) ≤ n)
    (hr : r ≤ n) (hb : b ≤ stepsPerStep n * k) :
    size + b + (r + 2 * (pos + size + 1)) + 2 ≤ stepsPerStep n * (a + 2 + k) := by
  rw [Nat.mul_add (stepsPerStep n), Nat.mul_add (stepsPerStep n)]
  have hK : stepsPerStep n * 2 = 4 * n := by rw [stepsPerStep]; omega
  omega

variable {W : ℕ} (S : Setting W)

































variable {S} {d pos q : ℕ} {s s₁ s₂ : Stmt} {σ σ' σ₁ σ₂ : State} {m : ℤ → BitVec W}

/-- The situation before a part t of the statement runs, in the same frame. -/
private theorem Start.sub (B : Start S d s σ pos q m) {t : Stmt} {pos' : ℕ} {m' : ℤ → BitVec W}
    (hcode : CodeAt S.code pos' (compileStmt S.toCodeLayout t pos'))
    (hpos : pos' + t.size S.F ≤ S.disp) (hw : t.width ≤ S.F) (hσ : σ'.Bounded S.lim)
    (R : Rel S.toSizes σ' q m') : Start S d t σ' pos' q m' :=
  { rel := R, low := B.low, high := B.high, codeAt := hcode, below := hpos, width := hw,
    bounded := hσ, room := B.room }

/-- The room on the stack, seen from the frame of a procedure that is called. -/
private theorem Start.room_succ (B : Start S d s σ pos q m) (hd : d < S.lim.depth) :
    q + S.F + 1 + S.F + (S.F + 1) * (S.lim.depth - (d + 1)) ≤ S.Q := by
  have := B.room
  rw [show S.lim.depth - d = S.lim.depth - (d + 1) + 1 by omega, Nat.mul_succ] at this
  omega

/-- The test of an if or a while that is at pos. -/
private theorem Start.test (B : Start S d s σ pos q m) {c : Cond} {l : ℕ}
    (hcode : CodeAt S.code pos (compileCond c l)) (hw : c.width ≤ S.F) (hs : c.Safe S.lim σ) :
    Decides S.code S.F pos c.size l m (c.Holds σ) :=
  decides_compileCond B.toFramed B.bounded c hcode hw hs

/-! ## Statements without calls -/

/-- skip: no code, no step. -/
private theorem sim_skip : Simulates S d .skip σ σ 0 := fun _ _ m B =>
  ⟨m, 0, { run := Steps.refl _, le := Nat.zero_le _, rel := B.rel, agree := AgreeOutside.refl _ m }⟩

/-- x := e: the code of e leaves the value in T₀, and two instructions store it in x. -/
private theorem sim_set {x : ℕ} {e : Expr} (hs : e.Safe S.lim σ) :
    Simulates S d (.set x e) σ { σ with loc := Function.update σ.loc x (e.val σ) }
      (e.cost + 1) := by
  intro pos q m B
  obtain ⟨hx, he⟩ := Stmt.width_set_le_iff.1 B.width
  obtain ⟨exprCode, setCode⟩ := codeAt_set B.codeAt
  have hpos : pos + (e.size + 2) ≤ S.disp := B.below
  -- T₀ := e
  obtain ⟨val, A⟩ := effects_compileExpr_of_width B.toFramed e 0 he hs (by omega)
  have A₁ := A.mono temps_subset_scratch
  have run₁ := steps_straight _ pos m exprCode (straight_compileExpr e 0)
  rw [length_compileExpr] at run₁
  -- x := T₀
  obtain ⟨m₂, run₂, R₂, A₂⟩ := steps_setVar (B.toFramed.same A₁) hx setCode val (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                                          Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                                          Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                                          Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                                          Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                                          Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                                          Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                                          Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                                          Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                                          or_false] <;>
                                                                                                        intros <;>
                                                                                                      omega))
  exact ⟨m₂, _, {
    run := (run₁.trans run₂).cast_pos (by rw [Stmt.size, Nat.add_assoc])
    le := le_stepsPerStep_mul (by omega) (by omega)
    rel := R₂
    agree := (A₁.mono scratch_subset_writable).trans A₂ }⟩

/-- The cell at a := e: the code of a and e leaves the values in T₀ and T₁, and one instruction
stores. -/
private theorem sim_store {a e : Expr} (hsa : a.Safe S.lim σ) (hse : e.Safe S.lim σ)
    (haddr : S.lim.Addr (a.val σ)) :
    Simulates S d (.store a e) σ
      { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) } (a.cost + e.cost + 1) := by
  intro pos q m B
  obtain ⟨ha, he⟩ := Stmt.width_store_le_iff.1 B.width
  have hpos : pos + (a.size + e.size + 1) ≤ S.disp := B.below
  -- T₀ := a; T₁ := e
  obtain ⟨m₁, run₁, va, ve, A₁⟩ := steps_pair B.toFramed B.codeAt ha he hsa hse
  -- the cell at T₀ := T₁
  have run₂ := run₁.trans (steps_store (codeAt_after_pair B.codeAt) va (S.inRange_addr haddr))
  rw [ve] at run₂
  exact ⟨_, _, {
    run := run₂.cast_pos (by rw [Stmt.size, Nat.add_assoc])
    le := le_stepsPerStep_mul (by omega) (by omega)
    rel := (B.rel.same A₁).setMem B.low haddr _
    agree := (A₁.mono scratch_subset_writable).update (mem_writable_of_addr haddr) _ }⟩

/-- s₁; s₂: the code of s₁, then the code of s₂. -/
private theorem sim_seq {c₁ c₂ : ℕ} (h₁ : Exec S.lim S.P d s₁ σ σ₁ c₁)
    (ih₁ : Simulates S d s₁ σ σ₁ c₁) (ih₂ : Simulates S d s₂ σ₁ σ₂ c₂) :
    Simulates S d (.seq s₁ s₂) σ σ₂ (c₁ + c₂) := by
  intro pos q m B
  obtain ⟨hw₁, hw₂⟩ := Stmt.width_seq_le_iff.1 B.width
  obtain ⟨firstCode, secondCode⟩ := codeAt_seq B.codeAt
  have hpos : pos + (s₁.size S.F + s₂.size S.F) ≤ S.disp := B.below
  obtain ⟨m₁, n₁, run₁, le₁, R₁, A₁⟩ := ih₁ _ _ _ (B.sub firstCode (by omega) hw₁ B.bounded B.rel)
  obtain ⟨m₂, n₂, run₂, le₂, R₂, A₂⟩ := ih₂ _ _ _
    (B.sub secondCode (by omega) hw₂ (h₁.bounded B.bounded) R₁)
  exact ⟨m₂, n₁ + n₂, {
    run := (run₁.trans run₂).cast_pos (by rw [Stmt.size, Nat.add_assoc])
    le := Nat.mul_add _ c₁ c₂ ▸ Nat.add_le_add le₁ le₂
    rel := R₂
    agree := A₁.trans A₂ }⟩

/-- if c then s₁ else s₂, when c holds: the test goes on to the code of s₁, and a jump leads over
the code of s₂. -/
private theorem sim_iteTrue {c : Cond} {k : ℕ} (hs : c.Safe S.lim σ) (holds : c.Holds σ)
    (ih : Simulates S d s₁ σ σ' k) : Simulates S d (.ite c s₁ s₂) σ σ' (c.cost + 1 + k) := by
  intro pos q m B
  obtain ⟨hwc, hw₁, -⟩ := Stmt.width_ite_le_iff.1 B.width
  obtain ⟨testCode, thenCode, jumpCode, -⟩ := codeAt_ite B.codeAt
  have hpos : pos + (c.size + s₁.size S.F + 1 + s₂.size S.F) ≤ S.disp := B.below
  -- the test
  obtain ⟨m₀, n₀, le₀, A₀, run₀⟩ := (B.test testCode hwc hs).of_holds holds
  -- the first branch
  obtain ⟨m₁, n₁, run₁, le₁, R₁, A₁⟩ := ih _ _ _
    (B.sub thenCode (by omega) hw₁ B.bounded (B.rel.same A₀))
  -- the jump over the second branch
  have run₂ := (run₀.trans run₁).trans (steps_jump jumpCode R₁.neg S.inRange_neg_one)
  exact ⟨m₁, n₀ + 1 + n₁, {
    run := (run₂.cast_count (by omega)).cast_pos (by rw [Stmt.size]; omega)
    le := add_le_stepsPerStep_mul (by omega) (by omega) le₁
    rel := R₁
    agree := (A₀.mono scratch_subset_writable).trans A₁ }⟩

/-- if c then s₁ else s₂, when c fails: the test jumps to the code of s₂. -/
private theorem sim_iteFalse {c : Cond} {k : ℕ} (hs : c.Safe S.lim σ) (fails : ¬ c.Holds σ)
    (ih : Simulates S d s₂ σ σ' k) : Simulates S d (.ite c s₁ s₂) σ σ' (c.cost + 1 + k) := by
  intro pos q m B
  obtain ⟨hwc, -, hw₂⟩ := Stmt.width_ite_le_iff.1 B.width
  obtain ⟨testCode, -, -, elseCode⟩ := codeAt_ite B.codeAt
  have hpos : pos + (c.size + s₁.size S.F + 1 + s₂.size S.F) ≤ S.disp := B.below
  -- the test
  obtain ⟨m₀, n₀, le₀, A₀, run₀⟩ := (B.test testCode hwc hs).of_fails fails
  -- the second branch
  obtain ⟨m₁, n₁, run₁, le₁, R₁, A₁⟩ := ih _ _ _
    (B.sub elseCode (by omega) hw₂ B.bounded (B.rel.same A₀))
  exact ⟨m₁, n₀ + n₁, {
    run := (run₀.trans run₁).cast_pos (by rw [Stmt.size]; omega)
    le := add_le_stepsPerStep_mul (by omega) (by omega) le₁
    rel := R₁
    agree := (A₀.mono scratch_subset_writable).trans A₁ }⟩

/-- while c do s, when c fails: the test jumps to the position after the loop. -/
private theorem sim_whileFalse {c : Cond} (hs : c.Safe S.lim σ) (fails : ¬ c.Holds σ) :
    Simulates S d (.while c s) σ σ (c.cost + 1) := by
  intro pos q m B
  obtain ⟨hwc, -⟩ := Stmt.width_while_le_iff.1 B.width
  obtain ⟨testCode, -, -⟩ := codeAt_while B.codeAt
  have hpos : pos + (c.size + s.size S.F + 1) ≤ S.disp := B.below
  obtain ⟨m₀, n₀, le₀, A₀, run₀⟩ := (B.test testCode hwc hs).of_fails fails
  exact ⟨m₀, n₀, {
    run := run₀.cast_pos (by rw [Stmt.size]; omega)
    le := le_stepsPerStep_mul (by omega) (by omega)
    rel := B.rel.same A₀
    agree := A₀.mono scratch_subset_writable }⟩

/-- while c do s, when c holds: the test goes on to the code of s, a jump leads back to the test,
and the loop runs again. -/
private theorem sim_whileTrue {c : Cond} {k₁ k₂ : ℕ} (hs : c.Safe S.lim σ) (holds : c.Holds σ)
    (h₁ : Exec S.lim S.P d s σ σ₁ k₁) (ih₁ : Simulates S d s σ σ₁ k₁)
    (ih₂ : Simulates S d (.while c s) σ₁ σ₂ k₂) :
    Simulates S d (.while c s) σ σ₂ (c.cost + 1 + k₁ + k₂) := by
  intro pos q m B
  obtain ⟨hwc, hw⟩ := Stmt.width_while_le_iff.1 B.width
  obtain ⟨testCode, bodyCode, jumpCode⟩ := codeAt_while B.codeAt
  have hpos : pos + (c.size + s.size S.F + 1) ≤ S.disp := B.below
  -- the test
  obtain ⟨m₀, n₀, le₀, A₀, run₀⟩ := (B.test testCode hwc hs).of_holds holds
  -- the body
  obtain ⟨m₁, n₁, run₁, le₁, R₁, A₁⟩ := ih₁ _ _ _
    (B.sub bodyCode (by omega) hw B.bounded (B.rel.same A₀))
  -- the jump back
  have run₂ := (run₀.trans run₁).trans (steps_jump jumpCode R₁.neg S.inRange_neg_one)
  -- the loop again
  obtain ⟨m₃, n₃, run₃, le₃, R₃, A₃⟩ := ih₂ _ _ _
    (B.sub B.codeAt B.below B.width (h₁.bounded B.bounded) R₁)
  exact ⟨m₃, n₀ + 1 + n₁ + n₃, {
    run := (run₂.trans run₃).cast_count (by omega)
    le := Nat.mul_add _ _ k₂ ▸ Nat.add_le_add (add_le_stepsPerStep_mul (by omega) (by omega) le₁)
        le₃
    rel := R₃
    agree := ((A₀.mono scratch_subset_writable).trans A₁).trans A₃ }⟩

/-! ## Calls -/

section call

variable {p x : ℕ} {args : List Expr}

/-- Entering a procedure: the arguments, the new frame with the position to return to, and the jump
to the entry e.  Afterwards the memory represents the state in which the procedure starts, in the
frame q + F + 1, and the stack cell before that frame holds the position after the jump.  Of the
stack, only cells from q + F on have changed. -/
private theorem steps_callEnter (B : Start S d (.call p args x) σ pos q m)
    (hsa : ∀ e ∈ args, e.Safe S.lim σ) (hd : d < S.lim.depth) {e : ℕ}
    (he : S.entry[p]? = some e) :
    ∃ m₂, Steps S.code (callSize S.F args) ⟨pos, m⟩ ⟨e, m₂⟩ ∧
      Rel S.toSizes ⟨frame (args.map (·.val σ)), σ.mem⟩ (q + S.F + 1) m₂ ∧
      m₂ (cStack (q + S.F)) = wd W ((pos + callSize S.F args : ℕ) : ℤ) ∧
      AgreeOutside (Writable S.toSizes (q + S.F)) m m₂ := by
  obtain ⟨-, hlen, hwa⟩ := Stmt.width_call_le_iff.1 B.width
  obtain ⟨frameCode, jumpCode, -⟩ := codeAt_call B.codeAt
  have hpos : pos + (callSize S.F args + 2) ≤ S.disp := B.below
  rw [List.getD_eq_getElem?_getD, he, Option.getD_some] at jumpCode
  -- the arguments: there are at most F of them, each of width at most F
  obtain ⟨vals, A⟩ := effects_argsCode B.toFramed args 0 hwa hsa (by omega)
  have A₁ := A.mono temps_subset_scratch
  -- the new frame
  obtain ⟨R₂, hret, A₂⟩ := effects_newFrame (B.toFramed.same A₁)
    ((Nat.le_add_right _ _).trans (B.room_succ hd)) args (by simpa using vals)
    (ret := pos + callSize S.F args) (by omega)
  have run₂ := steps_straight _ pos m frameCode
    (List.forall_mem_append.2 ⟨straight_argsCode _ _, straight_newFrame _ _ _⟩)
  rw [effects_append, List.length_append, length_argsCode, length_newFrame] at run₂
  -- the jump
  exact ⟨_, (run₂.trans (steps_jump jumpCode R₂.neg S.inRange_neg_one)).cast_count
    (by rw [callSize]; omega), R₂, hret, (A₁.mono scratch_subset_writable).trans A₂⟩

/-- Leaving a procedure whose frame is q + F + 1, when the stack cell before that frame holds the
position ret: the return sequence and the dispatcher.  The machine arrives at ret; RET holds the
result (local variable 0), FP points to the frame q, and otherwise only scratch cells have
changed. -/
private theorem steps_callLeave (S : Setting W) {ret : ℕ} (R : Rel S.toSizes σ (q + S.F + 1) m)
    (hcode : CodeAt S.code pos (epilogue S.toCodeLayout))
    (hret : m (cStack (q + S.F)) = wd W ret) (hlt : ret < S.disp) (hQ : q + S.F + 1 ≤ S.Q)
    (hF : 0 < S.F) :
    ∃ m', Steps S.code (epilogueSize + 2 * (ret + 1)) ⟨pos, m⟩ ⟨ret, m'⟩ ∧
      m' cFP = wd W (cStack q) ∧ m' cRET = wd W (σ.loc 0) ∧
      AgreeOutside (insert cFP (Scratch S.F)) m m' := by
  have hN := S.offsets_le
  -- RET := the cell at FP, which is local variable 0
  have run₁ := steps_load (i := cRET) hcode R.fp (S.inRange_stack hQ)
  rw [R.loc_zero hF] at run₁
  have A₁ := (AgreeOutside.refl (Scratch S.F) m).update (a := cRET) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                  Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                  Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                  Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                  Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                  Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                  Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                  Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                  Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                  Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                  Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                  or_false] <;>
                                                                                intros <;>
                                                                              omega)) (wd W (σ.loc 0))
  -- ADDR := FP + 2, the address of the stack cell before the frame
  have run₂ := run₁.trans (steps_add hcode.tail (R.same A₁).fp ((R.same A₁).pool 2 (by omega)))
  rw [cStack_succ_add] at run₂
  have A₂ := A₁.update (a := cADDR) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                    or_false] <;>
                                                  intros <;>
                                                omega)) (wd W (cStack (q + S.F)))
  -- RR := the cell at ADDR, which holds ret
  have run₃ := run₂.trans (steps_load hcode.tail.tail (Function.update_self _ _ _)
    (S.inRange_stack (by omega)))
  rw [A₂.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                            Light.Compiler.Scratch, Light.Compiler.Writable,
                            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                            or_false] <;>
                          intros <;>
                        omega)) hret] at run₃
  have A₃ := A₂.update (a := cRR) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                  Light.Compiler.Scratch, Light.Compiler.Writable,
                                                  Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                  Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                  Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                  Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                  Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                  Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                  Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                  Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                  Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                  or_false] <;>
                                                intros <;>
                                              omega)) (wd W ret)
  -- FP := FP + 2 (F + 1), the frame of the caller
  have run₄ := run₃.trans (steps_add hcode.tail.tail.tail (R.same A₃).fp ((R.same A₃).pool _ hN))
  rw [Nat.add_assoc q, cStack_add] at run₄
  -- the jump to the dispatcher
  have run₅ := run₄.trans (steps_jump hcode.tail.tail.tail.tail
    (by ((repeat
              (first
                | rw [Function.update_self]
                |
                  rw [Function.update_of_ne
                      (by
                        (simp only [Set.subset_def, Set.mem_compl_iff,
                                Light.Compiler.Constants, Light.Compiler.Scratch,
                                Light.Compiler.Writable, Light.Compiler.MainFrame,
                                Set.mem_union, Set.mem_insert_iff,
                                Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                Light.Compiler.mem_temps_iff,
                                Light.Compiler.mem_stack_iff,
                                Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                Light.Compiler.cONE, Light.Compiler.cZERO,
                                Light.Compiler.cNEG, Light.Compiler.cFP,
                                Light.Compiler.cADDR, Light.Compiler.cRET,
                                Light.Compiler.cRR, Light.Compiler.cNFP,
                                Light.Compiler.cD, Light.Compiler.cT,
                                Light.Compiler.cPool, Light.Compiler.cStack,
                                Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                false_or, or_false] <;>
                              intros <;>
                            omega))]));
          (exact (R.same A₃).neg))) S.inRange_neg_one)
  -- the dispatcher, which leaves -1 in RR
  have run₆ := run₅.trans (steps_dispatcher S.dispatcherAt hlt S.fits.pool_lt _
    (by ((repeat
              (first
                | rw [Function.update_self]
                |
                  rw [Function.update_of_ne
                      (by
                        (simp only [Set.subset_def, Set.mem_compl_iff,
                                Light.Compiler.Constants, Light.Compiler.Scratch,
                                Light.Compiler.Writable, Light.Compiler.MainFrame,
                                Set.mem_union, Set.mem_insert_iff,
                                Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                Light.Compiler.mem_temps_iff,
                                Light.Compiler.mem_stack_iff,
                                Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                Light.Compiler.cONE, Light.Compiler.cZERO,
                                Light.Compiler.cNEG, Light.Compiler.cFP,
                                Light.Compiler.cADDR, Light.Compiler.cRET,
                                Light.Compiler.cRR, Light.Compiler.cNFP,
                                Light.Compiler.cD, Light.Compiler.cT,
                                Light.Compiler.cPool, Light.Compiler.cStack,
                                Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                false_or, or_false] <;>
                              intros <;>
                            omega))]));
          (exact (R.same A₃).one))) (by repeat
                                            (first
                                              | rw [Function.update_self]
                                              |
                                                rw [Function.update_of_ne
                                                    (by
                                                      (simp only [Set.subset_def, Set.mem_compl_iff,
                                                              Light.Compiler.Constants, Light.Compiler.Scratch,
                                                              Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                              Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                                                              Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                              Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                              Light.Compiler.cARG1, Light.Compiler.cARG2,
                                                              Light.Compiler.cRESULT, Light.Compiler.cONE,
                                                              Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                              Light.Compiler.cFP, Light.Compiler.cADDR,
                                                              Light.Compiler.cRET, Light.Compiler.cRR,
                                                              Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                                                              Light.Compiler.cPool, Light.Compiler.cStack,
                                                              Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                              or_false] <;>
                                                            intros <;>
                                                          omega))])))
  exact ⟨_, run₆, by repeat
                           (first
                             | rw [Function.update_self]
                             |
                               rw [Function.update_of_ne
                                   (by
                                     (simp only [Set.subset_def, Set.mem_compl_iff,
                                             Light.Compiler.Constants, Light.Compiler.Scratch,
                                             Light.Compiler.Writable, Light.Compiler.MainFrame,
                                             Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                                             Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                             Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                             Light.Compiler.cARG1, Light.Compiler.cARG2,
                                             Light.Compiler.cRESULT, Light.Compiler.cONE,
                                             Light.Compiler.cZERO, Light.Compiler.cNEG,
                                             Light.Compiler.cFP, Light.Compiler.cADDR,
                                             Light.Compiler.cRET, Light.Compiler.cRR,
                                             Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                                             Light.Compiler.cPool, Light.Compiler.cStack,
                                             Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                             or_false] <;>
                                           intros <;>
                                         omega))]), by repeat
                                                         (first
                                                           | rw [Function.update_self]
                                                           |
                                                             rw [Function.update_of_ne
                                                                 (by
                                                                   (simp only [Set.subset_def, Set.mem_compl_iff,
                                                                           Light.Compiler.Constants, Light.Compiler.Scratch,
                                                                           Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                                           Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                                                                           Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                           Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                           Light.Compiler.cARG1, Light.Compiler.cARG2,
                                                                           Light.Compiler.cRESULT, Light.Compiler.cONE,
                                                                           Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                           Light.Compiler.cFP, Light.Compiler.cADDR,
                                                                           Light.Compiler.cRET, Light.Compiler.cRR,
                                                                           Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                                                                           Light.Compiler.cPool, Light.Compiler.cStack,
                                                                           Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                           or_false] <;>
                                                                         intros <;>
                                                                       omega))]),
    ((A₃.mono (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                            Light.Compiler.Scratch, Light.Compiler.Writable,
                            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                            or_false] <;>
                          intros <;>
                        omega))).update (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                    or_false] <;>
                                                  intros <;>
                                                omega)) _).update (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                              Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                              Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                              Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                              Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                              Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                              Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                              Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                              Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                              Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                              Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                              or_false] <;>
                                                                            intros <;>
                                                                          omega)) _⟩

/-- x := p(args): enter, the body, leave, store the result. -/
private theorem sim_call {body : Stmt} {k : ℕ} (hsa : ∀ e ∈ args, e.Safe S.lim σ)
    (hp : S.P[p]? = some body) (hd : d < S.lim.depth)
    (ih : Simulates S (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ σ' k) :
    Simulates S d (.call p args x) σ ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩
      ((args.map Expr.cost).sum + 2 + k) := by
  intro pos q m B
  obtain ⟨hx, -, -⟩ := Stmt.width_call_le_iff.1 B.width
  obtain ⟨e, he, procCode, hend⟩ := S.bodyAt p body hp
  obtain ⟨-, -, resultCode⟩ := codeAt_call B.codeAt
  have hpos : pos + (callSize S.F args + 2) ≤ S.disp := B.below
  have hq := B.low
  have hroom := B.room_succ hd
  -- enter
  obtain ⟨m₁, run₁, R₁, hret, A₁⟩ := steps_callEnter B hsa hd he
  -- the body, in the frame q + F + 1
  obtain ⟨m₂, n₂, run₂, le₂, R₂, A₂⟩ := ih e (q + S.F + 1) m₁
    { rel := R₁, low := by omega, high := by omega, codeAt := procCode.left, below := by omega,
      width := S.width body (List.mem_of_getElem? hp),
      bounded := bounded_callFrame B.bounded args hsa, room := hroom }
  -- the body writes the stack only from its frame on, so the position to return to is still there
  have hret₂ := A₂.read (a := cStack (q + S.F)) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                or_false] <;>
                                                              intros <;>
                                                            omega)) hret
  -- leave
  obtain ⟨m₃, run₃, hfp, hres, A₃⟩ := steps_callLeave S R₂
    (procCode.right.cast_pos (by rw [length_compileStmt])) hret₂ (by omega) (by omega)
    (Nat.zero_lt_of_lt hx)
  -- since the call began, the stack has changed only from cell q + F on: the local variables of the
  -- caller are as before, and the memory is as the procedure left it
  have A : AgreeOutside (Writable S.toSizes (q + S.F)) m m₃ :=
    (A₁.trans (A₂.mono (writable_subset_writable (by omega)))).trans
      (A₃.mono (Set.insert_subset (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                Light.Compiler.Scratch, Light.Compiler.Writable,
                                                Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                or_false] <;>
                                              intros <;>
                                            omega)) scratch_subset_writable))
  have I₃ : Framed S.toSizes ⟨σ.loc, σ'.mem⟩ q m₃ := ⟨R₂.of_agreeOutside A₃ (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                                        Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                                        Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                                        Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                                        Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                                        Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                                        Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                                        Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                                        Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                                        Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                                        Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                                        or_false] <;>
                                                                                                      intros <;>
                                                                                                    omega)) hfp
    (fun y hy => A.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                    or_false] <;>
                                  intros <;>
                                omega)) (B.rel.loc y hy))
    fun a ha => A₃.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                      Light.Compiler.Scratch, Light.Compiler.Writable,
                                      Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                      Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                      Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                      Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                      Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                      Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                      Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                      Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                      Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                      or_false] <;>
                                    intros <;>
                                  omega)) (R₂.mem a ha), hq, B.high⟩
  -- store the result
  obtain ⟨m₄, run₄, R₄, A₄⟩ := steps_setVar I₃ hx resultCode hres (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                            Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                            or_false] <;>
                                                                                          intros <;>
                                                                                        omega))
  exact ⟨m₄, _, {
    run := (((run₁.trans run₂).trans run₃).trans run₄).cast_pos (by rw [Stmt.size, Nat.add_assoc])
    le := call_le_stepsPerStep_mul hpos (by omega) le₂
    rel := R₄
    agree := (A.mono (writable_subset_writable (by omega))).trans A₄ }⟩

end call

/-! ## The theorem -/

/-- **The simulation theorem.**  The code of a statement matches every run of the statement. -/
theorem sim (S : Setting W) {c : ℕ} (h : Exec S.lim S.P d s σ σ' c) :
    Simulates S d s σ σ' c := by
  induction h with
  | skip => exact sim_skip
  | set hs => exact sim_set hs
  | store hsa hse haddr => exact sim_store hsa hse haddr
  | seq h₁ _ ih₁ ih₂ => exact sim_seq h₁ ih₁ ih₂
  | iteTrue hs holds _ ih => exact sim_iteTrue hs holds ih
  | iteFalse hs fails _ ih => exact sim_iteFalse hs fails ih
  | whileFalse hs fails => exact sim_whileFalse hs fails
  | whileTrue hs holds h₁ _ ih₁ ih₂ => exact sim_whileTrue hs holds h₁ ih₁ ih₂
  | call hsa hp hd _ ih => exact sim_call hsa hp hd ih

end Light.Compiler

end
end

section


/-!
# The start-up code

A compiled program may start on any memory: nothing is assumed about the cells below -2.  Its first
three instructions and its start-up code write everything that the compiled statements rely on.
`startMem F N m` is the memory in which the outermost statement starts, if the run starts in m.

* `rel_startMem`: it represents the state in which the local variables 1 and 2 hold the two
  arguments (the contents of the cells -1 and -2) and all other local variables hold 0.
* `agreeOutside_startMem`: it differs from m only in the registers for 1, 0, -1, in the pool, in FP
  and in the outermost frame.
* `steps_start`: the machine gets from position 0 to the outermost statement in N + F + 9 steps.

The code has three pieces: the numbers 1, 0, -1 (`headStraight`), the pool (`poolCode`), the
outermost frame (`frameCode`).  There is no store among them, so the cells that a piece may change
are read off its text (`agreeOutside_effects`).  What a piece writes is found by running it: the two
loops unrolled in the code are inductions (`effects_poolCode`, `effects_zeroCode`).
-/

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

variable {W : ℕ} {F N : ℕ} {m : ℤ → BitVec W}

/-! ## The numbers 1, 0, -1 -/

private theorem effects_headStraight (m : ℤ → BitVec W) :
    effects headStraight m =
      Function.update (Function.update (Function.update m cONE (wd W 1)) cZERO (wd W 0)) cNEG
        (wd W (-1)) := by
  simp only [headStraight, effects_cons, effects_nil]
  rw [effect_one, effect_sub cZERO (by repeat
                                         (first
                                           | rw [Function.update_self]
                                           |
                                             rw [Function.update_of_ne
                                                 (by
                                                   (simp only [Set.subset_def, Set.mem_compl_iff,
                                                           Light.Compiler.Constants, Light.Compiler.Scratch,
                                                           Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                           Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                                                           Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                           Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                           Light.Compiler.cARG1, Light.Compiler.cARG2,
                                                           Light.Compiler.cRESULT, Light.Compiler.cONE,
                                                           Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                           Light.Compiler.cFP, Light.Compiler.cADDR,
                                                           Light.Compiler.cRET, Light.Compiler.cRR,
                                                           Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                                                           Light.Compiler.cPool, Light.Compiler.cStack,
                                                           Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                           or_false] <;>
                                                         intros <;>
                                                       omega))])) (by repeat
                                                                        (first
                                                                          | rw [Function.update_self]
                                                                          |
                                                                            rw [Function.update_of_ne
                                                                                (by
                                                                                  (simp only [Set.subset_def, Set.mem_compl_iff,
                                                                                          Light.Compiler.Constants, Light.Compiler.Scratch,
                                                                                          Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                                                          Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                                                                                          Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                          Light.Compiler.cARG1, Light.Compiler.cARG2,
                                                                                          Light.Compiler.cRESULT, Light.Compiler.cONE,
                                                                                          Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                          Light.Compiler.cFP, Light.Compiler.cADDR,
                                                                                          Light.Compiler.cRET, Light.Compiler.cRR,
                                                                                          Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                                                                                          Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                          or_false] <;>
                                                                                        intros <;>
                                                                                      omega))])),
    effect_sub cNEG (by repeat
                          (first
                            | rw [Function.update_self]
                            |
                              rw [Function.update_of_ne
                                  (by
                                    (simp only [Set.subset_def, Set.mem_compl_iff,
                                            Light.Compiler.Constants, Light.Compiler.Scratch,
                                            Light.Compiler.Writable, Light.Compiler.MainFrame,
                                            Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                                            Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                            Light.Compiler.cARG1, Light.Compiler.cARG2,
                                            Light.Compiler.cRESULT, Light.Compiler.cONE,
                                            Light.Compiler.cZERO, Light.Compiler.cNEG,
                                            Light.Compiler.cFP, Light.Compiler.cADDR,
                                            Light.Compiler.cRET, Light.Compiler.cRR,
                                            Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                                            Light.Compiler.cPool, Light.Compiler.cStack,
                                            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                            or_false] <;>
                                          intros <;>
                                        omega))])) (by repeat
                                                         (first
                                                           | rw [Function.update_self]
                                                           |
                                                             rw [Function.update_of_ne
                                                                 (by
                                                                   (simp only [Set.subset_def, Set.mem_compl_iff,
                                                                           Light.Compiler.Constants, Light.Compiler.Scratch,
                                                                           Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                                           Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                                                                           Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                           Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                           Light.Compiler.cARG1, Light.Compiler.cARG2,
                                                                           Light.Compiler.cRESULT, Light.Compiler.cONE,
                                                                           Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                           Light.Compiler.cFP, Light.Compiler.cADDR,
                                                                           Light.Compiler.cRET, Light.Compiler.cRR,
                                                                           Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                                                                           Light.Compiler.cPool, Light.Compiler.cStack,
                                                                           Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                           or_false] <;>
                                                                         intros <;>
                                                                       omega))]))]
  rfl

/-- The three registers after the first three instructions. -/
private theorem effects_headStraight_consts (m : ℤ → BitVec W) :
    effects headStraight m cONE = wd W 1 ∧ effects headStraight m cZERO = wd W 0 ∧
      effects headStraight m cNEG = wd W (-1) := by
  rw [effects_headStraight]
  refine ⟨?_, ?_, ?_⟩ <;> repeat
                                (first
                                  | rw [Function.update_self]
                                  |
                                    rw [Function.update_of_ne
                                        (by
                                          (simp only [Set.subset_def, Set.mem_compl_iff,
                                                  Light.Compiler.Constants, Light.Compiler.Scratch,
                                                  Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                  Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                                                  Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                  Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                  Light.Compiler.cARG1, Light.Compiler.cARG2,
                                                  Light.Compiler.cRESULT, Light.Compiler.cONE,
                                                  Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                  Light.Compiler.cFP, Light.Compiler.cADDR,
                                                  Light.Compiler.cRET, Light.Compiler.cRR,
                                                  Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                                                  Light.Compiler.cPool, Light.Compiler.cStack,
                                                  Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                  or_false] <;>
                                                intros <;>
                                              omega))])

/-! ## The pool -/

private theorem poolCode_succ (N : ℕ) :
    poolCode (N + 1) = poolCode N ++ [.add (cPool (N + 1)) (cPool N) cONE] := by
  simp [poolCode, List.range_succ]

private theorem agreeOutside_poolCode (N : ℕ) (m : ℤ → BitVec W) :
    AgreeOutside (Pool N) m (effects (poolCode N) m) := by
  refine agreeOutside_effects (l := poolCode N)
    (List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun n hn => ?_⟩) m
  · show cPool 0 ∈ Pool N
    (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
            Light.Compiler.Scratch, Light.Compiler.Writable,
            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
            or_false] <;>
          intros <;>
        omega)
  · have := List.mem_range.1 hn
    show cPool (n + 1) ∈ Pool N
    (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
            Light.Compiler.Scratch, Light.Compiler.Writable,
            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
            or_false] <;>
          intros <;>
        omega)

/-- After `poolCode N` the pool holds the numbers 0, …, N. -/
private theorem effects_poolCode (hone : m cONE = wd W 1) (N : ℕ) :
    ∀ n ≤ N, effects (poolCode N) m (cPool n) = wd W n := by
  induction N with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    simp only [poolCode, List.range_zero, List.map_nil, effects_cons, effects_nil]
    rw [effect_sub _ hone hone, Function.update_self]
    rfl
  | succ N ih =>
    intro n hn
    rw [poolCode_succ, effects_append, effects_cons, effects_nil,
      effect_add _ (ih N le_rfl) ((agreeOutside_poolCode N m).read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                               Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                               Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                               Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                               Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                               Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                               Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                               Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                               Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                               Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                               Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                               or_false] <;>
                                                                             intros <;>
                                                                           omega)) hone)]
    obtain rfl | hlt := hn.eq_or_lt
    · rw [Function.update_self]
      push_cast
      rfl
    · rw [Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                             Light.Compiler.Scratch, Light.Compiler.Writable,
                                             Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                             Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                             Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                             Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                             Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                             Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                             Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                             Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                             Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                             or_false] <;>
                                           intros <;>
                                         omega)), ih n (by omega)]





private theorem agreeOutside_poolMem (N : ℕ) (m : ℤ → BitVec W) :
    AgreeOutside (Constants N) m (poolMem N m) := by
  refine AgreeOutside.trans_union ?_ (agreeOutside_poolCode N _)
  rw [effects_headStraight]
  exact (((AgreeOutside.refl _ m).update (by simp) _).update (by simp) _).update (by simp) _

/-- The code for the pool leaves the numbers 1, 0, -1 in their registers. -/
private theorem poolMem_consts (N : ℕ) (m : ℤ → BitVec W) :
    poolMem N m cONE = wd W 1 ∧ poolMem N m cZERO = wd W 0 ∧ poolMem N m cNEG = wd W (-1) := by
  obtain ⟨one, zero, neg⟩ := effects_headStraight_consts m
  have keep := agreeOutside_poolCode N (effects headStraight m)
  exact ⟨keep.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                 Light.Compiler.Scratch, Light.Compiler.Writable,
                                 Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                 Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                 Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                 Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                 Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                 Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                 Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                 Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                 Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                 or_false] <;>
                               intros <;>
                             omega)) one, keep.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                or_false] <;>
                                                              intros <;>
                                                            omega)) zero, keep.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                                Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                                Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                                Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                                Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                                Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                                Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                                Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                                Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                                Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                                Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                                or_false] <;>
                                                                                              intros <;>
                                                                                            omega)) neg⟩

private theorem poolMem_pool (m : ℤ → BitVec W) {n : ℕ} (hn : n ≤ N) :
    poolMem N m (cPool n) = wd W n :=
  effects_poolCode (effects_headStraight_consts m).1 N n hn

/-! ## The outermost frame -/

private theorem zeroCode_succ (F : ℕ) :
    zeroCode (F + 1) = zeroCode F ++ [.sub (cStack (mainFrame + F)) cONE cONE] := by
  simp [zeroCode, List.range_succ]

/-- The instructions of `zeroCode` write into the outermost frame. -/
private theorem writesIn_zeroCode (F : ℕ) : ∀ i ∈ zeroCode F, WritesIn (MainFrame F) i :=
  List.forall_mem_map.2 fun x hx => by
    have := List.mem_range.1 hx
    show cStack (mainFrame + x) ∈ MainFrame F
    (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
            Light.Compiler.Scratch, Light.Compiler.Writable,
            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
            or_false] <;>
          intros <;>
        omega)

/-- The local variables of the outermost frame hold zeros. -/
private theorem effects_zeroCode (hone : m cONE = wd W 1) (F : ℕ) :
    ∀ x < F, effects (zeroCode F) m (cStack (mainFrame + x)) = wd W 0 := by
  induction F with
  | zero => exact fun x hx => absurd hx x.not_lt_zero
  | succ F ih =>
    intro x hx
    have hone' := (agreeOutside_effects (writesIn_zeroCode F) m).read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                  Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                  Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                  Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                  Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                  Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                  Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                  Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                  Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                  Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                  Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                  or_false] <;>
                                                                                intros <;>
                                                                              omega)) hone
    rw [zeroCode_succ, effects_append, effects_cons, effects_nil, effect_sub _ hone' hone']
    obtain rfl | hlt := (Nat.lt_succ_iff.1 hx).eq_or_lt
    · rw [Function.update_self]
      rfl
    · rw [Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                             Light.Compiler.Scratch, Light.Compiler.Writable,
                                             Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                             Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                             Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                             Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                             Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                             Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                             Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                             Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                             Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                             or_false] <;>
                                           intros <;>
                                         omega)), ih x hlt]

private theorem agreeOutside_frameCode (h3 : 3 ≤ F) (m : ℤ → BitVec W) :
    AgreeOutside ({cFP} ∪ MainFrame F) m (effects (frameCode F) m) := by
  refine agreeOutside_effects (l := frameCode F) (List.forall_mem_cons.2 ⟨?_,
    List.forall_mem_append.2 ⟨fun i hi => ?_, List.forall_mem_cons.2 ⟨?_,
      List.forall_mem_singleton.2 ?_⟩⟩⟩) m
  · -- FP := 0 - 2 mainFrame
    exact Or.inl rfl
  · -- the zeros
    exact (writesIn_zeroCode F i hi).mono Set.subset_union_right
  · -- local variable 1 := the first argument
    show cStack (mainFrame + 1) ∈ _
    (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
            Light.Compiler.Scratch, Light.Compiler.Writable,
            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
            or_false] <;>
          intros <;>
        omega)
  · -- local variable 2 := the second argument
    show cStack (mainFrame + 2) ∈ _
    (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
            Light.Compiler.Scratch, Light.Compiler.Writable,
            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
            or_false] <;>
          intros <;>
        omega)

/-- The code for the outermost frame: FP, then zeros, then the two arguments. -/
private theorem effects_frameCode {i j : ℤ} (hzero : m cZERO = wd W 0)
    (hpool : m (cPool (2 * mainFrame)) = wd W (2 * mainFrame : ℕ)) (hi : m cARG1 = wd W i)
    (hj : m cARG2 = wd W j) (F : ℕ) :
    effects (frameCode F) m =
      Function.update (Function.update
        (effects (zeroCode F) (Function.update m cFP (wd W (cStack mainFrame))))
        (cStack (mainFrame + 1)) (wd W i)) (cStack (mainFrame + 2)) (wd W j) := by
  -- what the last two instructions read has not been written since the beginning
  have read (a : ℤ) (ha : a ∉ MainFrame F) (hfp : a ≠ cFP) :
      effects (zeroCode F) (Function.update m cFP (wd W (cStack mainFrame))) a = m a :=
    ((agreeOutside_effects (writesIn_zeroCode F) _).cell ha).trans (Function.update_of_ne hfp _ _)
  have zero := (read cZERO (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                       Light.Compiler.Scratch, Light.Compiler.Writable,
                                       Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                       Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                       Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                       Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                       Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                       Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                       Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                       Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                       Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                       or_false] <;>
                                     intros <;>
                                   omega)) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                       Light.Compiler.Scratch, Light.Compiler.Writable,
                                                       Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                       Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                       Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                       Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                       Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                       Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                       Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                       Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                       Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                       or_false] <;>
                                                     intros <;>
                                                   omega))).trans hzero
  have arg1 := (read cARG1 (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                       Light.Compiler.Scratch, Light.Compiler.Writable,
                                       Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                       Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                       Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                       Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                       Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                       Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                       Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                       Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                       Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                       or_false] <;>
                                     intros <;>
                                   omega)) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                       Light.Compiler.Scratch, Light.Compiler.Writable,
                                                       Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                       Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                       Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                       Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                       Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                       Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                       Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                       Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                       Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                       or_false] <;>
                                                     intros <;>
                                                   omega))).trans hi
  have arg2 := (read cARG2 (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                       Light.Compiler.Scratch, Light.Compiler.Writable,
                                       Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                       Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                       Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                       Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                       Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                       Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                       Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                       Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                       Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                       or_false] <;>
                                     intros <;>
                                   omega)) (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                       Light.Compiler.Scratch, Light.Compiler.Writable,
                                                       Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                       Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                       Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                       Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                       Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                       Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                       Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                       Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                       Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                       or_false] <;>
                                                     intros <;>
                                                   omega))).trans hj
  simp only [frameCode, effects_cons, effects_append, effects_nil]
  -- FP := 0 - 2 mainFrame
  rw [effect_sub cFP hzero hpool, show (0 : ℤ) - (2 * mainFrame : ℕ) = cStack mainFrame from rfl]
  -- after the zeros: local variable 1 := the first argument + 0
  rw [effect_add _ arg1 zero, add_zero]
  -- local variable 2 := the second argument + 0
  rw [effect_add _ (by ((repeat
                             (first
                               | rw [Function.update_self]
                               |
                                 rw [Function.update_of_ne
                                     (by
                                       (simp only [Set.subset_def, Set.mem_compl_iff,
                                               Light.Compiler.Constants, Light.Compiler.Scratch,
                                               Light.Compiler.Writable, Light.Compiler.MainFrame,
                                               Set.mem_union, Set.mem_insert_iff,
                                               Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                               Light.Compiler.mem_temps_iff,
                                               Light.Compiler.mem_stack_iff,
                                               Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                               Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                               Light.Compiler.cONE, Light.Compiler.cZERO,
                                               Light.Compiler.cNEG, Light.Compiler.cFP,
                                               Light.Compiler.cADDR, Light.Compiler.cRET,
                                               Light.Compiler.cRR, Light.Compiler.cNFP,
                                               Light.Compiler.cD, Light.Compiler.cT,
                                               Light.Compiler.cPool, Light.Compiler.cStack,
                                               Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                               false_or, or_false] <;>
                                             intros <;>
                                           omega))]));
                         (exact arg2))) (by ((repeat
                                                  (first
                                                    | rw [Function.update_self]
                                                    |
                                                      rw [Function.update_of_ne
                                                          (by
                                                            (simp only [Set.subset_def, Set.mem_compl_iff,
                                                                    Light.Compiler.Constants, Light.Compiler.Scratch,
                                                                    Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                                    Set.mem_union, Set.mem_insert_iff,
                                                                    Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                                                    Light.Compiler.mem_temps_iff,
                                                                    Light.Compiler.mem_stack_iff,
                                                                    Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                                                    Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                    Light.Compiler.cONE, Light.Compiler.cZERO,
                                                                    Light.Compiler.cNEG, Light.Compiler.cFP,
                                                                    Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                    Light.Compiler.cRR, Light.Compiler.cNFP,
                                                                    Light.Compiler.cD, Light.Compiler.cT,
                                                                    Light.Compiler.cPool, Light.Compiler.cStack,
                                                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                                                    false_or, or_false] <;>
                                                                  intros <;>
                                                                omega))]));
                                              (exact zero))), add_zero]

/-! ## The memory in which the outermost statement starts -/





private theorem startMem_eq (F N : ℕ) (m : ℤ → BitVec W) :
    startMem F N m = effects (frameCode F) (poolMem N m) := effects_append _ _ _

/-- The start-up code changes only the registers for 1, 0, -1, the pool, FP and the outermost
frame. -/
theorem agreeOutside_startMem (h3 : 3 ≤ F) (N : ℕ) (m : ℤ → BitVec W) :
    AgreeOutside (Constants N ∪ ({cFP} ∪ MainFrame F)) m (startMem F N m) :=
  startMem_eq F N m ▸ (agreeOutside_poolMem N m).trans_union (agreeOutside_frameCode h3 _)

/-- After the start-up code the memory represents the state in which the outermost statement
starts: the local variables 1 and 2 hold the two arguments, all others 0.  Nothing is assumed about
the cells below -2 of the initial memory. -/
theorem rel_startMem (Z : Sizes W) (h3 : 3 ≤ Z.F) (hpool : 2 * mainFrame ≤ Z.disp) {μ : ℕ → ℤ}
    {i j : ℤ} (hm : ∀ a < Z.lim.space, m (a : ℤ) = wd W (μ a)) (hi : m cARG1 = wd W i)
    (hj : m cARG2 = wd W j) :
    Rel Z ⟨frame [0, i, j], μ⟩ mainFrame (startMem Z.F Z.disp m) := by
  obtain ⟨one, zero, neg⟩ := poolMem_consts Z.disp m
  have keep₁ := agreeOutside_poolMem Z.disp m
  have keep₂ := agreeOutside_frameCode h3 (poolMem Z.disp m)
  have written := effects_frameCode zero (poolMem_pool m hpool) (keep₁.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                          Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                          Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                          Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                          Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                          Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                          Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                          Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                          Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                          or_false] <;>
                                                                                        intros <;>
                                                                                      omega)) hi)
    (keep₁.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                              Light.Compiler.Scratch, Light.Compiler.Writable,
                              Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                              Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                              Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                              Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                              Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                              Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                              Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                              Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                              Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                              or_false] <;>
                            intros <;>
                          omega)) hj) Z.F
  have zeros (x : ℕ) (hx : x < Z.F) (h1 : x ≠ 1) (h2 : x ≠ 2) :
      effects (frameCode Z.F) (poolMem Z.disp m) (cStack (mainFrame + x)) = wd W 0 := by
    rw [written, Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                   Light.Compiler.Scratch, Light.Compiler.Writable,
                                                   Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                   Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                   Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                   Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                   Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                   Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                   Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                   Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                   Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                   or_false] <;>
                                                 intros <;>
                                               omega)), Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                          Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                          Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                          Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                          Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                          Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                          Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                          Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                          Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                          or_false] <;>
                                                                                        intros <;>
                                                                                      omega))]
    exact effects_zeroCode (by ((repeat
                                     (first
                                       | rw [Function.update_self]
                                       |
                                         rw [Function.update_of_ne
                                             (by
                                               (simp only [Set.subset_def, Set.mem_compl_iff,
                                                       Light.Compiler.Constants, Light.Compiler.Scratch,
                                                       Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                       Set.mem_union, Set.mem_insert_iff,
                                                       Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                                       Light.Compiler.mem_temps_iff,
                                                       Light.Compiler.mem_stack_iff,
                                                       Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                                       Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                       Light.Compiler.cONE, Light.Compiler.cZERO,
                                                       Light.Compiler.cNEG, Light.Compiler.cFP,
                                                       Light.Compiler.cADDR, Light.Compiler.cRET,
                                                       Light.Compiler.cRR, Light.Compiler.cNFP,
                                                       Light.Compiler.cD, Light.Compiler.cT,
                                                       Light.Compiler.cPool, Light.Compiler.cStack,
                                                       Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                                       false_or, or_false] <;>
                                                     intros <;>
                                                   omega))]));
                                 (exact one))) Z.F x hx
  rw [startMem_eq]
  exact {
    one := keep₂.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                    or_false] <;>
                                  intros <;>
                                omega)) one
    zero := keep₂.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                     Light.Compiler.Scratch, Light.Compiler.Writable,
                                     Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                     Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                     Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                     Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                     Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                     Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                     Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                     Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                     Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                     or_false] <;>
                                   intros <;>
                                 omega)) zero
    neg := keep₂.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                    or_false] <;>
                                  intros <;>
                                omega)) neg
    pool := fun n hn => keep₂.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                 Light.Compiler.Scratch, Light.Compiler.Writable,
                                                 Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                 Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                 Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                 Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                 Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                 Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                 Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                 Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                 Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                 or_false] <;>
                                               intros <;>
                                             omega)) (poolMem_pool m hn)
    fp := by
      rw [written, Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                     Light.Compiler.Scratch, Light.Compiler.Writable,
                                                     Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                     Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                     Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                     Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                     Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                     Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                     Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                     Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                     Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                     or_false] <;>
                                                   intros <;>
                                                 omega)), Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                            Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                            Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                            Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                            Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                            Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                            Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                            Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                            Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                            Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                            Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                            or_false] <;>
                                                                                          intros <;>
                                                                                        omega)),
        (agreeOutside_effects (writesIn_zeroCode Z.F) _).cell (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                          Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                          Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                          Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                          Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                          Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                          Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                          Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                          Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                          or_false] <;>
                                                                        intros <;>
                                                                      omega)), Function.update_self]
    loc := fun x hx => match x with
      | 0 => zeros 0 hx (by omega) (by omega)
      | 1 => by rw [written, Function.update_of_ne (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                               Light.Compiler.Scratch, Light.Compiler.Writable,
                                                               Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                               Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                               Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                               Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                               Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                               Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                               Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                               Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                               Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                               or_false] <;>
                                                             intros <;>
                                                           omega))]; exact Function.update_self ..
      | 2 => by rw [written]; exact Function.update_self ..
      | x + 3 => zeros (x + 3) hx (by omega) (by omega)
    mem := fun a ha => keep₂.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                Light.Compiler.Scratch, Light.Compiler.Writable,
                                                Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                or_false] <;>
                                              intros <;>
                                            omega)) (keep₁.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                              Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                              Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                              Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                              Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                              Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                              Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                              Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                              Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                              Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                              Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                              or_false] <;>
                                                                            intros <;>
                                                                          omega)) (hm a ha)) }

/-! ## The run from the first instruction to the outermost statement -/

private theorem straight_headStraight : ∀ i ∈ headStraight, Straight i := by
  simp [headStraight, Straight]

private theorem straight_startStraight (F N : ℕ) : ∀ i ∈ startStraight F N, Straight i := by
  simp [startStraight, poolCode, frameCode, zeroCode, Straight, or_imp, forall_and]

private theorem length_startStraight (F N : ℕ) : (startStraight F N).length = N + F + 4 := by
  simp +arith [startStraight, poolCode, frameCode, zeroCode]

/-- From the first instruction to the outermost statement. -/
theorem steps_start (P : Program) (p0 : ℕ) (dec : Bool) (hneg : InRange W (-1))
    (m : ℤ → BitVec W) :
    Steps (compileProgram P p0 dec) (dispPos P dec + frameSize P + 9) ⟨0, m⟩
      ⟨mainPos, startMem (frameSize P) (dispPos P dec) m⟩ := by
  have head := codeAt_headCode P p0 dec
  have start := codeAt_startCode P p0 dec
  obtain ⟨-, -, neg₀⟩ := effects_headStraight_consts m
  obtain ⟨-, -, neg⟩ := poolMem_consts (dispPos P dec) m
  have neg₁ : startMem (frameSize P) (dispPos P dec) m cNEG = wd W (-1) := by
    rw [startMem_eq, (agreeOutside_frameCode (three_le_frameSize P) _).cell (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                                                                        Light.Compiler.Scratch, Light.Compiler.Writable,
                                                                                        Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                                                                        Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                                                                        Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                                                                        Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                                        Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                                                                        Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                                        Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                                                                        Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                                                                        Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                                                                        or_false] <;>
                                                                                      intros <;>
                                                                                    omega)), neg]
  -- 1, 0, -1; jump to the start-up code; the start-up code; jump back
  refine ((((steps_straight _ 0 m head.left straight_headStraight).trans
    (steps_jump head.right neg₀ hneg)).trans
    (steps_straight _ _ _ start.left (straight_startStraight _ _))).trans
    (steps_jump start.right neg₁ hneg)).cast_count ?_
  rw [length_startStraight, show headStraight.length = 3 from rfl]
  omega

end Light.Compiler

end
end

section


/-!
# The compiler is correct on whole programs

`compileProgram_correct`: if the call of procedure p0 of the light program P ends after c
steps, the compiled program gives its verdict within `ramSteps P dec c` = c₀ + K c steps, where c₀
and K depend on the text of P (and on dec) only.  If the memory of the machine held the memory of
the light program and the two arguments before (`Input`), it holds the final memory afterwards, with
the result in the cell -3 (`Outcome`).

The run of the machine has three parts.

1. The start-up code (`steps_start`) leads to a memory that represents the first state
   (`rel_startMem`).
2. The outermost statement is the call of p0.  The compiled program satisfies what the simulation
   theorem assumes (`setting`, `start_mainStmt`), so `sim` gives a run of at most K c steps to a
   memory that represents the last state.
3. The code that follows copies the result to the cell -3 and gives the verdict (`steps_tail`).

Each part comes with the set of cells that it may change.  The cells below `-lowCell` and the cells
from `lim.space` on are in none of the three sets (`not_mem_of_far`), and neither are the cells -1
and -2.

The notions of the compiler and of its proof are in the namespace `Light.Compiler`.  The statements
about programs name four of them, which are in `Light`: `compileProgram`, `mainStmt`, `verdictOf`,
`ramSteps`.  The passage to the notions of the word RAM also uses `compileProgram_correct` with
`Fits`, `Holds`, `Input` and `Outcome`, the cells `cARG1`, `cARG2`, `cRESULT`, and the numbers
`startCost`, `stepsPerStep`, `dispPos`, `frameSize`, `stackCells`, `lowCell`.
-/

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr exec)

variable {W : ℕ}

/-! ## The verdict -/













/-- The code that follows the outermost statement gets there in at most three steps. -/
private theorem steps_tail {code : List Instr} {pos : ℕ} {dec : Bool}
    (hcode : CodeAt code pos (tailCode dec pos)) {m : ℤ → BitVec W} {r : ℤ}
    (hres : m (cStack mainFrame) = wd W r) (hzero : m cZERO = wd W 0) (hr : InRange W (-r)) :
    ∃ (n : ℕ) (cfg : Cfg W), n ≤ 3 ∧ Steps code n ⟨pos, m⟩ cfg ∧ Verdict code dec r m cfg := by
  -- the cell for the result := the result
  have copy : Steps code 1 ⟨pos, m⟩ ⟨pos + 1, Function.update m cRESULT (wd W r)⟩ :=
    add_zero r ▸ steps_add hcode hres hzero
  cases dec with
  | false =>
    -- accept
    have read : Function.update m cRESULT (wd W r) cRESULT = wd W r := Function.update_self ..
    exact ⟨1, _, by omega, copy, step_accept hcode.tail.head, read,
      (AgreeOutside.refl _ m).update (by simp) _⟩
  | true =>
    have rest : CodeAt code (pos + 1)
      [.sub cD cZERO (cStack mainFrame), .bltz cD (pos + 4), .reject, .accept] := hcode.tail
    -- D := 0 - the result; go to accept if D < 0; reject
    have run := (copy.trans (steps_sub rest (by ((repeat
                                                      (first
                                                        | rw [Function.update_self]
                                                        |
                                                          rw [Function.update_of_ne
                                                              (by
                                                                (simp only [Set.subset_def, Set.mem_compl_iff,
                                                                        Light.Compiler.Constants, Light.Compiler.Scratch,
                                                                        Light.Compiler.Writable, Light.Compiler.MainFrame,
                                                                        Set.mem_union, Set.mem_insert_iff,
                                                                        Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                                                        Light.Compiler.mem_temps_iff,
                                                                        Light.Compiler.mem_stack_iff,
                                                                        Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                                                        Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                                                        Light.Compiler.cONE, Light.Compiler.cZERO,
                                                                        Light.Compiler.cNEG, Light.Compiler.cFP,
                                                                        Light.Compiler.cADDR, Light.Compiler.cRET,
                                                                        Light.Compiler.cRR, Light.Compiler.cNFP,
                                                                        Light.Compiler.cD, Light.Compiler.cT,
                                                                        Light.Compiler.cPool, Light.Compiler.cStack,
                                                                        Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                                                        false_or, or_false] <;>
                                                                      intros <;>
                                                                    omega))]));
                                                  (exact hzero)))
      (by ((repeat
                (first
                  | rw [Function.update_self]
                  |
                    rw [Function.update_of_ne
                        (by
                          (simp only [Set.subset_def, Set.mem_compl_iff,
                                  Light.Compiler.Constants, Light.Compiler.Scratch,
                                  Light.Compiler.Writable, Light.Compiler.MainFrame,
                                  Set.mem_union, Set.mem_insert_iff,
                                  Set.mem_singleton_iff, Set.mem_ofPred_eq,
                                  Light.Compiler.mem_temps_iff,
                                  Light.Compiler.mem_stack_iff,
                                  Light.Compiler.mem_pool_iff, Light.Compiler.cARG1,
                                  Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                  Light.Compiler.cONE, Light.Compiler.cZERO,
                                  Light.Compiler.cNEG, Light.Compiler.cFP,
                                  Light.Compiler.cADDR, Light.Compiler.cRET,
                                  Light.Compiler.cRR, Light.Compiler.cNFP,
                                  Light.Compiler.cD, Light.Compiler.cT,
                                  Light.Compiler.cPool, Light.Compiler.cStack,
                                  Light.Compiler.mainFrame, ne_eq, true_or, or_true,
                                  false_or, or_false] <;>
                                intros <;>
                              omega))]));
            (exact hres))))).trans
      (steps_bltz rest.tail (Function.update_self ..) (by rwa [zero_sub]))
    have keep : AgreeOutside {cRESULT, cD} m
        (Function.update (Function.update m cRESULT (wd W r)) cD (wd W (0 - r))) :=
      ((AgreeOutside.refl _ m).update (by simp) _).update (by simp) _
    have read : Function.update (Function.update m cRESULT (wd W r)) cD (wd W (0 - r)) cRESULT =
        wd W r := by
      repeat
        (first
          | rw [Function.update_self]
          |
            rw [Function.update_of_ne
                (by
                  (simp only [Set.subset_def, Set.mem_compl_iff,
                          Light.Compiler.Constants, Light.Compiler.Scratch,
                          Light.Compiler.Writable, Light.Compiler.MainFrame,
                          Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                          Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                          Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                          Light.Compiler.cARG1, Light.Compiler.cARG2,
                          Light.Compiler.cRESULT, Light.Compiler.cONE,
                          Light.Compiler.cZERO, Light.Compiler.cNEG,
                          Light.Compiler.cFP, Light.Compiler.cADDR,
                          Light.Compiler.cRET, Light.Compiler.cRR,
                          Light.Compiler.cNFP, Light.Compiler.cD, Light.Compiler.cT,
                          Light.Compiler.cPool, Light.Compiler.cStack,
                          Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                          or_false] <;>
                        intros <;>
                      omega))])
    by_cases hpos : 0 < r
    · rw [if_pos (by omega)] at run
      exact ⟨3, _, le_rfl, run,
        (step_accept rest.tail.tail.tail.head).trans (by simp [verdictOf, hpos]), read, keep⟩
    · rw [if_neg (by omega)] at run
      exact ⟨3, _, le_rfl, run,
        (step_reject rest.tail.tail.head).trans (by simp [verdictOf, hpos]), read, keep⟩

/-! ## Time and space of the compiled program -/




















private theorem frame_le_stackCells (P : Program) (lim : Limits) :
    mainFrame + frameSize P + 1 ≤ stackCells P lim := by
  have := Nat.le_mul_of_pos_right (frameSize P + 1) (show 0 < lim.depth + 1 by omega)
  unfold stackCells
  omega

/-! ## The setting of the simulation theorem -/

section setting

variable {lim : Limits} {P : Program} {p0 : ℕ} {dec : Bool}



















variable (hfit : Fits W lim (dispPos P dec) (stackCells P lim))

/-- The outermost statement is at `mainPos` and runs in the frame `mainFrame`. -/
private theorem start_mainStmt {σ : State} {m : ℤ → BitVec W} (hσ : σ.Bounded lim)
    (R : Rel (setting P p0 dec hfit).toSizes σ mainFrame m) :
    Start (setting P p0 dec hfit) 0 (mainStmt p0) σ mainPos mainFrame m where
  rel := R
  low := by decide
  high := (Nat.le_succ _).trans (frame_le_stackCells P lim)
  codeAt := codeAt_mainStmt P p0 dec
  below := by
    have := two_mul_frameSize_add_le_dispPos P dec
    simp only [size_mainStmt, setting, codeLayout, mainPos]
    omega
  width := (width_mainStmt p0).trans_le (three_le_frameSize P)
  bounded := hσ
  room := by
    simp only [setting, codeLayout, stackCells, Nat.sub_zero, Nat.mul_succ]
    omega

/-- The cells below `-lowCell` and the cells from `lim.space` on are not among those that the
start-up code, the outermost statement or the code for the verdict may change. -/
private theorem not_mem_of_far {a : ℤ}
    (ha : a < -(lowCell P dec lim : ℤ) ∨ (lim.space : ℤ) ≤ a) :
    a ∉ Constants (dispPos P dec) ∪ ({cFP} ∪ MainFrame (frameSize P)) ∪
      Writable (setting P p0 dec hfit).toSizes mainFrame ∪ {cRESULT, cD} := by
  have hframe := frame_le_stackCells P lim
  have htemps := two_mul_frameSize_add_le_dispPos P dec
  have hstack : 2 * stackCells P lim ≤ lowCell P dec lim := le_max_left _ _
  have hpool : 25 + 4 * dispPos P dec ≤ lowCell P dec lim := le_max_right _ _
  simp only [Writable, setting, codeLayout]
  rcases ha with ha | ha <;> (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                     Light.Compiler.Scratch, Light.Compiler.Writable,
                                     Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                     Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                     Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                     Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                     Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                     Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                     Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                     Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                     Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                     or_false] <;>
                                   intros <;>
                                 omega)

end setting

/-! ## The theorem -/































/-- **The compiler is correct.**  Let the call of procedure p0 of the program P on the arguments i,
j and the memory μ end after c steps within the limits, and let the word size fit the limits.  Then
the compiled program, started on any memory whose cells `a ≥ 0` hold the words of μ and whose
cells -1 and -2 hold i and j, gives its verdict within `startCost + stepsPerStep · c` steps.  Then
the cell -3 holds the result of the procedure and the cells `a ≥ 0` hold the final memory.  The
cells -1 and -2, the cells below `-lowCell` and the cells from `lim.space` on are unchanged.  The
two constants of the time depend on the text of P and on dec only. -/
theorem compileProgram_correct {lim : Limits} {P : Program} {p0 : ℕ} {dec : Bool} {μ : ℕ → ℤ}
    {i j : ℤ} {σ' : State} {c : ℕ} {m : ℤ → BitVec W}
    (h : Exec lim P 0 (mainStmt p0) ⟨frame [0, i, j], μ⟩ σ' c)
    (hfit : Fits W lim (dispPos P dec) (stackCells P lim)) (hm : Input lim μ i j m) :
    ∃ m' : ℤ → BitVec W, exec (compileProgram P p0 dec) (ramSteps P dec c) 0 m
        = some (verdictOf dec (σ'.loc 0), m') ∧ Outcome lim P dec m σ' m' := by
  have hF := three_le_frameSize P
  have hdisp := two_mul_frameSize_add_le_dispPos P dec
  have hσ : State.Bounded lim ⟨frame [0, i, j], μ⟩ :=
    bounded_frame (by simp [hm.arg1_le, hm.arg2_le, (abs_nonneg i).trans hm.arg1_le]) hm.bounded
  have hσ' := h.bounded hσ
  -- the start-up code
  have run₁ := steps_start P p0 dec (setting P p0 dec hfit).inRange_neg_one m
  have keep₁ := agreeOutside_startMem hF (dispPos P dec) m
  -- the outermost statement
  obtain ⟨m', n, fin⟩ := sim (setting P p0 dec hfit) h mainPos mainFrame _ (start_mainStmt hfit hσ
    (rel_startMem _ hF (by simp only [setting, codeLayout, mainFrame]; omega)
      (fun a _ => hm.rep a) hm.arg1 hm.arg2))
  have hn : n ≤ stepsPerStep (dispPos P dec) * c := fin.le
  have run₂ := fin.run.cast_pos (p' := tailPos (frameSize P))
    (by simp only [tailPos, size_mainStmt, setting, codeLayout])
  -- the verdict
  obtain ⟨k, cfg, hk, run₃, tail⟩ := steps_tail (codeAt_tailCode P p0 dec)
    (fin.rel.loc 0 (show 0 < frameSize P by omega)) fin.rel.zero
    (hfit.inRange (by rw [abs_neg]; exact hσ'.1 0))
  have run := (run₁.trans run₂).trans run₃
  have keep := (keep₁.trans_union fin.agree).trans_union tail.agree
  have far (a : ℤ) ha : cfg.mem a = m a := keep.cell (not_mem_of_far hfit ha)
  refine ⟨cfg.mem, exec_mono (c := ⟨0, m⟩) (exec_of_steps run tail.verdict) ?_,
    { holds := ⟨fun a => ?_, hσ'.2⟩
      result := tail.result ▸ toInt_wd (hfit.inRange (hσ'.1 0))
      arg1 := keep.cell (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                    or_false] <;>
                                  intros <;>
                                omega))
      arg2 := keep.cell (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                    Light.Compiler.Scratch, Light.Compiler.Writable,
                                    Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                    Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                    Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                    Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                    Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                    Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                    Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                    Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                    Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                    or_false] <;>
                                  intros <;>
                                omega))
      far := far }⟩
  · simp only [ramSteps, startCost]
    omega
  · by_cases ha : a < lim.space
    · exact tail.agree.read (by (simp only [Set.subset_def, Set.mem_compl_iff, Light.Compiler.Constants,
                                         Light.Compiler.Scratch, Light.Compiler.Writable,
                                         Light.Compiler.MainFrame, Set.mem_union, Set.mem_insert_iff,
                                         Set.mem_singleton_iff, Set.mem_ofPred_eq, Light.Compiler.mem_temps_iff,
                                         Light.Compiler.mem_stack_iff, Light.Compiler.mem_pool_iff,
                                         Light.Compiler.cARG1, Light.Compiler.cARG2, Light.Compiler.cRESULT,
                                         Light.Compiler.cONE, Light.Compiler.cZERO, Light.Compiler.cNEG,
                                         Light.Compiler.cFP, Light.Compiler.cADDR, Light.Compiler.cRET,
                                         Light.Compiler.cRR, Light.Compiler.cNFP, Light.Compiler.cD,
                                         Light.Compiler.cT, Light.Compiler.cPool, Light.Compiler.cStack,
                                         Light.Compiler.mainFrame, ne_eq, true_or, or_true, false_or,
                                         or_false] <;>
                                       intros <;>
                                     omega)) (fin.rel.mem a ha)
    · rw [far _ (Or.inr (by exact_mod_cast not_lt.1 ha)), h.mem_outside a (not_lt.1 ha)]
      exact hm.rep a

end Light.Compiler

end
end

section


/-!
# A polynomial bound in the parameters fits in a word

The running-time claims hold at every word size W ≥ b (log₂ p₁ + ⋯ + log₂ p_r + 1), where p₁, …, p_r
are the parameters of the instance and the slope b is chosen with the program (`Admissible`).  A
light program states its limits as a polynomial in the parameters,
`polyBound s k params` = 2^s ((p₁ + 1) ⋯ (p_r + 1))^k.

The main fact is `polyBound_le`: this bound is at most 2^W as soon as b ≥ s + k r + k.  Each factor
p + 1 is at most 2^(log₂ p + 1) (`prod_succ_le`), so with S the sum of the logarithms the bound is
at most 2^(s + k (S + r)), and s + k (S + r) ≤ (s + k r + k) (S + 1) ≤ W.
-/

@[expose] public section

namespace Light

open ThreeSumApsp.WordRam


































/-- The bound is positive. -/
theorem one_le_polyBound (s k : ℕ) (params : List ℕ) : 1 ≤ polyBound s k params := by
  have : 0 < (params.map (· + 1)).prod := List.prod_pos (by simp)
  exact Nat.mul_pos (by positivity) (by positivity)



































/-- A power of two times the bound is a bound of the same form. -/
theorem polyBound_mul (s s' k : ℕ) (params : List ℕ) :
    2 ^ s' * polyBound s k params = polyBound (s' + s) k params := by
  simp only [polyBound, pow_add, mul_assoc]









end Light

end
end

section


/-!
# Problems, solvers, and the interpretation of "is solved in time T" in the light language

A *task* is a problem together with a calling convention: which arguments a procedure gets, what the
memory holds when it is called, and what the result and the memory have to be when it returns.
`Solves task P p T need` says that procedure number `p` of the program `P` solves the task within
`T` steps, if the limits of the run allow for `need`.  A reduction of the paper is a *host*: a
procedure that calls an arbitrary solver of another task.

Conventions.

* A solver gets sizes, a bound `U` on the absolute values of the numbers, the addresses of its
  arrays, and as last argument the free pointer `fr`.  All inputs and outputs lie below `fr`.  The
  solver may write its output segments and any cell from `fr` on, and no other cell.  Nothing is
  assumed about the cells from `fr` on, so a solver can be called again and again.
* A solver has to be correct for every valid bound `U` that it is given.
* A solver is a pair of a program and a procedure number.  What is proved about it holds for every
  program that begins with this program, so a host appends its own procedures.

A `Task` is a problem whose time and need depend on a size and a bound.  `TaskN` and `SolvesN` are
the same notions with a list of parameters.
-/

@[expose] public section

namespace Light

open ThreeSumApsp

/-! ## Limits -/






























/-! ## Specifications of single routines -/






/-! ## Tasks and solvers -/



































/-- **A solver meets the specification that its task prescribes**, in every program that begins with
its program. -/
theorem Solves.meets {task : Task} {P₀ : Program} {p : ℕ} {T₀ : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (h : _root_.Light.Solves task P₀ p T₀ need) (R : Program) {lim : Limits} {d : ℕ} (x : task.Inst) {μ : ℕ → ℤ}
    (fr : ℕ) (hpre : task.Pre x μ fr) (hok : (need (task.size x) (task.bound x)).Ok lim fr d) :
    Meets lim (P₀ ++ R) p d (task.args x ++ [(fr : ℤ)]) μ (T₀ (task.size x) (task.bound x))
      (task.Post x μ fr) := by
  obtain ⟨body, hp, hb⟩ := h
  exact ⟨body, getElem?_append_of_eq_some hp R, hb R lim d x μ fr hpre hok⟩












































/-! ## Hosts -/






















/-! ## Tasks with a list of parameters -/














































end Light

end
end

section


/-!
# The notions of solving are monotone

That the program `P` with slope `b` solves the problem on the instances in `dom` within time `T`, at
every admissible word size, stays true for a larger slope, a smaller set of instances and a larger
time bound (`Solves.mono`).  The same holds for a two-stage data structure (`IsDataStructure.mono`).

* The item statements on the problems of the end statement use `SolvesWithin`.  It is `Solves` for
  the problem `ofEnd Q`, whose instances carry their size and a bound on their numbers
  (`solvesWithin_iff`, `solvedInTimeAt_iff`).

* A statement "there are a program and a constant `C` such that the time is at most `C f(x)`" stays
  true for every bound `g` with `f = O(g)`: `exists_solves_of_dominated`, and
  `exists_isDataStructure_of_dominated` for a data structure.
* For the bounds `O(n^a (log n)^e)` in one size: a larger exponent (`SolvedInTime.mono_exponent`),
  and a larger exponent that absorbs the logarithms (`SolvedInPolylogTime.solvedInTime`).
-/

public section

namespace ThreeSumApsp.WordRam

open EndStatement (Instr)
open Filter

/-! ## The problems of the end statement as problems in the sense of `Problem` -/
























































/-! ## Monotonicity -/

/-- `Solves` stays true for a larger slope, a smaller set of instances and a larger time bound. -/
theorem Solves.mono {prob : Problem} {P : List Instr} {b b' : ℕ} {dom dom' : prob.Inst → Prop}
    {T T' : prob.Inst → ℝ} (h : _root_.ThreeSumApsp.WordRam.Solves prob P b dom T) (hb : b ≤ b') (hdom : ∀ x, dom' x → dom x)
    (hT : ∀ x, dom' x → T x ≤ T' x) : _root_.ThreeSumApsp.WordRam.Solves prob P b' dom' T' := by
  intro x hx bits hadm
  obtain ⟨t, verdict, c, ht, he, ha⟩ :=
    h x (hdom x hx) bits (le_trans (Nat.mul_le_mul_right _ hb) hadm)
  exact ⟨t, verdict, c, ht.trans (hT x hx), he, ha⟩



















/-! ## Bounds up to a constant -/

































/-! ## Bounds in one size -/


































end ThreeSumApsp.WordRam

end
end

section


/-!
# From runs of light programs to the running-time notions of the word RAM

`Solves` says what it means that a program of the word RAM solves a problem within a time bound, and
`IsDataStructure` that two programs form a data structure.  This file gives the corresponding
notions for light programs (`ProgramSolves`, `ProgramIsDataStructure`; what they ask on one instance
are the structures `ProgramSolvesAt` and `ProgramIsDataStructureAt`), which speak only about `Exec`,
and proves that the compiled programs satisfy the notions of the word RAM with time C · T + C, where
C depends on the compiled program only (`solves_of_programSolves`, `isDataStructure_of_program`).

1. **Word size.**  The limits of the run are polynomial in the parameters of the instance (`Small`),
   so they fit every admissible word size of slope `slopeOf` (`fits_of_small`).
2. **Time and space.**  c steps become at most C · c + C steps (`ramSteps_le`); calls nested d deep
   reach at most C · d + C cells below 0 (`lowCell_le`).
3. **Runs.**  Each run is one use of `compileProgram_correct`.  A solver is one run from the initial
   memory (`input_loadWords`).  A data structure is one such run for the preprocessing and then an
   induction on the list of queries, each of them one run (`serves_of_program`).
4. **From specifications.**  The runs that the two notions ask for come from specifications of the
   procedures (`Meets.main`, `AnswersQueries.of_meets`).
5. **The additive constant.**  If T ≥ 1, the bound C · (A · T) + C is at most C (A + 1) · T
   (`solves_of_programSolves_scaled`, `isDataStructure_of_program_scaled`).
-/

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light

open ThreeSumApsp Compiler
open EndStatement (exec loadWords)

/-! ## The notion for light programs -/












































/-! ## The word size -/













/-- The word size fits the limits if the limits, the largest number N of the pool and the number Q
of cells of the stack, with the factors of `Fits`, are below a number B ≤ 2^W. -/
private theorem fits_of_lt {W : ℕ} {lim : Limits} {N Q B : ℕ} (hB : B ≤ 2 ^ W)
    (hword : 2 * (2 * lim.word + 2) < (B : ℤ)) (hspace : 2 * lim.space < B) (hstack : 4 * Q < B)
    (hpool : 2 * N < B) : Fits W lim N Q := by
  have hB' : (B : ℤ) ≤ (2 : ℤ) ^ W := by exact_mod_cast hB
  constructor <;> omega

/-- Limits that are polynomial in the parameters fit every admissible word size. -/
theorem fits_of_small {W s k r b : ℕ} {params : List ℕ} {lim : Limits} (P : Program) (dec : Bool)
    (h : Small s k params lim) (hadm : Admissible b params W) (hr : params.length ≤ r)
    (hb : slopeOf P dec s k r ≤ b) : Fits W lim (dispPos P dec) (stackCells P lim) := by
  have hword := h.word
  have hspace := h.space
  have hdepth := h.depth
  set pb := polyBound s k params with hpb
  have hpb_pos : 1 ≤ pb := one_le_polyBound s k params
  -- the text's constant times the polynomial is below 2^W
  have hB : 2 ^ textBoundBits P dec * pb ≤ 2 ^ W := by
    rw [hpb, polyBound_mul]
    exact polyBound_le hadm hr (by unfold slopeOf at hb; omega)
  have hlt : textBound P dec * pb < 2 ^ textBoundBits P dec * pb :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) hpb_pos
  have htext : textBound P dec * pb
      = 32 * pb + 8 * ((frameSize P + 1) * pb) + 2 * (dispPos P dec * pb) := by
    unfold textBound; ring
  -- and each of the four numbers is below the text's constant times the polynomial
  have hstack : (frameSize P + 1) * (lim.depth + 1) ≤ 2 * ((frameSize P + 1) * pb) :=
    (Nat.mul_le_mul_left _ (by omega : lim.depth + 1 ≤ 2 * pb)).trans_eq (by ring)
  have hpool : dispPos P dec ≤ dispPos P dec * pb := Nat.le_mul_of_pos_right _ hpb_pos
  refine fits_of_lt hB ?_ ?_ ?_ ?_
  · -- 2 (2 word + 2) ≤ 4 pb + 4 ≤ 8 pb
    have : ((8 * pb : ℕ) : ℤ) < ((2 ^ textBoundBits P dec * pb : ℕ) : ℤ) := by
      exact_mod_cast (by omega : 8 * pb < 2 ^ textBoundBits P dec * pb)
    omega
  · -- 2 space ≤ 2 pb
    omega
  · -- 4 (4 + (F + 1) (depth + 1)) ≤ 16 pb + 8 (F + 1) pb
    unfold stackCells mainFrame
    omega
  · -- 2 N ≤ 2 N pb
    omega

/-! ## Time and space -/










/-- The time of a compiled program. -/
theorem ramSteps_le (P : Program) (dec : Bool) (c : ℕ) :
    (ramSteps P dec c : ℝ) ≤ (timeConst P dec : ℝ) * (c : ℝ) + timeConst P dec := by
  have hstart : startCost P dec ≤ timeConst P dec := by unfold timeConst; omega
  have hsim : stepsPerStep (dispPos P dec) ≤ timeConst P dec := by unfold timeConst; omega
  have : ramSteps P dec c ≤ timeConst P dec * c + timeConst P dec :=
    (Nat.add_comm _ _).trans_le (Nat.add_le_add (Nat.mul_le_mul_right c hsim) hstart)
  exact_mod_cast this

private theorem ramSteps_le_of_le (P : Program) (dec : Bool) {c : ℕ} {T : ℝ} (h : (c : ℝ) ≤ T) :
    (ramSteps P dec c : ℝ) ≤ (timeConst P dec : ℝ) * T + timeConst P dec :=
  (ramSteps_le P dec c).trans (by gcongr)





































/-! ## Runs from the initial memory -/

section run

variable {W : ℕ} {lim : Limits} {μ : ℕ → ℤ}

/-- The initial memory holds the input, and zeros in the cells of the two arguments. -/
theorem input_loadWords (W : ℕ) {ws : List ℤ} (h0 : 0 ≤ lim.word) (h : ∀ v ∈ ws, |v| ≤ lim.word) :
    Input lim (memOf ws) 0 0 (loadWords W ws) where
  rep := loadWords_mem_nat W ws
  bounded := AbsLe.abs_getD_le h0 h
  arg1 := loadWords_mem_neg W ws (by decide)
  arg2 := loadWords_mem_neg W ws (by decide)
  arg1_le := by simpa using h0
  arg2_le := by simpa using h0

/-- Reading the output: a cell of a memory that holds μ, as a signed word. -/
theorem Compiler.Holds.output {c : ℤ → BitVec W} (h : Holds W lim μ c) {N Q : ℕ}
    (hfit : Fits W lim N Q) (off i : ℕ) : WordRam.output c off i = μ (off + i) := by
  rw [WordRam.output, ← Nat.cast_add, h.rep]
  exact toInt_wd (hfit.inRange (h.bounded _))

end run

/-! ## Solvers -/

/-- **The compiled program solves the problem on the word RAM**, within C · T + C steps, C depending
on the compiled program only. -/
theorem solves_of_programSolves {prob : Problem} {P : Program} {p0 : ℕ} {dec : Bool} {s k r : ℕ}
    {dom : prob.Inst → Prop} {T : prob.Inst → ℝ} (h : ProgramSolves prob P p0 dec s k dom T)
    (hr : ∀ x, (prob.params x).length ≤ r) :
    _root_.ThreeSumApsp.WordRam.Solves prob (compileProgram P p0 dec) (slopeOf P dec s k r) dom
      fun x => (timeConst P dec : ℝ) * T x + timeConst P dec := by
  intro x hx W hadm
  obtain ⟨lim, σ', c, h⟩ := h x hx
  have hfit := fits_of_small P dec h.small hadm (hr x) le_rfl
  obtain ⟨cfg, hrun, out⟩ :=
    compileProgram_correct h.run hfit (input_loadWords W h.small.nonneg h.input_fits)
  refine ⟨_, _, cfg, ramSteps_le_of_le P dec h.time, hrun, ?_⟩
  rw [show output cfg (prob.input x).length = fun i => σ'.mem ((prob.input x).length + i) from
    funext (out.holds.output hfit _)]
  exact h.answer

/-! ## The two-stage data structure -/








































































































/-! ## Absorbing the additive constant -/



































end Light

end
end

section


/-!
# From a solver of a task to a program for the layout of the end statement

A solver gets its size, the bound on the numbers and its addresses as arguments.  A problem of the
end statement has a fixed layout: cell 0 holds the size n, then comes the input, then the output;
the bound U = n^κ is not in the memory.  For every κ one more procedure, `topBody`, is appended to
the program of the solver.  It reads n.  At size 0 it answers at once.  Otherwise it forms U = n^κ
by κ multiplications and n², computes the addresses, calls the solver, and returns the result of
the solver (for a decision problem) or 1.

`Wrap` collects what has to be said about a problem and a task for this to work.  `Wrap.body_ends`
and `Wrap.body_ends_zero` follow the procedure through its text, `Wrap.small` bounds the word size,
the memory and the depth that the run needs by a polynomial in n, and `Wrap.realized` is the
conclusion: if the task is solved in time T, then the problem is solved on the word RAM within a
constant times T.
-/

@[expose] public section

namespace Light

open ThreeSumApsp ThreeSumApsp.WordRam

variable {lim : Limits} {P : Program} {d : ℕ}




















/-- The loop that is written out κ times turns U = 1 into U = n^κ. -/
theorem pow_spec {n : ℕ} (hn : 1 ≤ n) (a : ℤ) (μ : ℕ → ℤ) : ∀ κ : ℕ, ((n ^ κ : ℕ) : ℤ) ≤ lim.word →
    Ends lim P d (powStmt κ) ⟨frame [a, n, 1], μ⟩ (4 * κ) (· = ⟨frame [a, n, ((n ^ κ : ℕ) : ℤ)], μ⟩)
  | 0, _ => Ends.skip (by simp)
  | κ + 1, hw => by
    have hle : ((n ^ κ : ℕ) : ℤ) ≤ ((n ^ (κ + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right hn (by omega)
    have hval : ((n ^ κ : ℕ) : ℤ) * n = ((n ^ (κ + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    unfold powStmt
    refine Ends.next (4 * κ) ((pow_spec hn a μ κ (hle.trans hw)).mono le_rfl ?_)
    rintro _ rfl
    -- U := U * n
    refine Ends.setTo ((n ^ (κ + 1) : ℕ) : ℤ) rfl ⟨?_, ?_⟩
    · simp only [Light.Expr.Safe, Light.Expr.val, Light.Expr.cost, Light.Op.eval,
         Light.Cond.Holds, Light.Cond.cost, Light.Cond.Safe, Function.update_apply,
         reduceIte, true_and, and_true, Nat.reduceEqDiff, Nat.cast_ofNat,
         Nat.cast_zero, Nat.cast_one, ]
      change |((n ^ κ : ℕ) : ℤ) * n| ≤ lim.word
      rw [hval, abs_of_nonneg (Int.natCast_nonneg _)]
      exact hw
    · exact hval

























/-! ## The problems of `EndStatement` -/

section OfEnd

variable {Q : EndStatement.Problem} (x : Bounded Q)

/-- Cell 0 holds the size. -/
theorem ofEnd_cell0 (loc : ℕ → ℤ) : (M (k 0)).val ⟨loc, memOf ((ofEnd Q).input x)⟩ = x.n := by
  simp [memOf]

/-- All cells of the input are within the size and the bound. -/
theorem ofEnd_input_le : ∀ a ∈ (ofEnd Q).input x, |a| ≤ ((x.n + x.U + 1 : ℕ) : ℤ) := by
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · rw [abs_of_nonneg (by positivity)]
    push_cast
    omega
  · have := Bounded.abs_le ha
    push_cast
    omega

/-- Cell 0 may be read. -/
theorem safe_cell0 {lim : Limits} {σ : State} (h0 : 0 ≤ lim.word) (h1 : 1 ≤ lim.space) :
    (M (k 0)).Safe lim σ := by
  simp only [Light.Expr.Safe, Light.Expr.val, Light.Expr.cost, Light.Op.eval,
    Light.Cond.Holds, Light.Cond.cost, Light.Cond.Safe, Function.update_apply,
    reduceIte, true_and, and_true, Nat.reduceEqDiff, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ]
  exact ⟨h0, le_rfl, by omega⟩

end OfEnd

/-! ## Polynomials in the size -/

/-- A polynomial in `n` and `U = n^κ` is a polynomial in `n`. -/
private theorem polyBound_pow_le (s k κ n : ℕ) {r : ℕ} (hr : (κ + 1) * k ≤ r) :
    polyBound s k [n, n ^ κ] ≤ 2 ^ (s + k) * (n + 1) ^ r := by
  have hpos : 1 ≤ n + 1 := by omega
  have hU : n ^ κ + 1 ≤ 2 * (n + 1) ^ κ := by
    have h1 : n ^ κ ≤ (n + 1) ^ κ := Nat.pow_le_pow_left (by omega) κ
    have h2 : 1 ≤ (n + 1) ^ κ := Nat.one_le_pow _ _ hpos
    omega
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  calc 2 ^ s * ((n + 1) * (n ^ κ + 1)) ^ k
      ≤ 2 ^ s * ((n + 1) * (2 * (n + 1) ^ κ)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hU) k)
    _ = 2 ^ (s + k) * (n + 1) ^ ((κ + 1) * k) := by
        rw [show (n + 1) * (2 * (n + 1) ^ κ) = 2 * (n + 1) ^ (κ + 1) by ring, mul_pow, ← pow_mul,
          pow_add]
        ring
    _ ≤ 2 ^ (s + k) * (n + 1) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos hr)




































namespace Wrap

variable {Q : EndStatement.Problem} {task : Task} {dec : Bool}


























/-- The limits of the run leave that room. -/
theorem room (w : Wrap Q task dec) (need : ℕ → ℕ → Need) (x : Bounded Q) :
    w.Room need x (w.limits need x) := by
  have hfr := w.fr_pos x
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only [limits] <;> omega





/-- The run of the outermost procedure on an instance of size at least 1. -/
theorem body_ends (w : Wrap Q task dec) {P : Program} {p : ℕ} {Tn : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (hsol : _root_.Light.Solves task P p Tn need) (κ : ℕ) (x : Bounded Q) (hn : 1 ≤ x.n) (hU : x.U = x.n ^ κ)
    {lim : Limits} (hroom : w.Room need x lim) :
    Ends lim (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
      ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ (Tn x.n x.U + w.bodySteps κ) (Answered x dec) := by
  have hbound := hroom.bound
  have hcells := hroom.cells
  have hdepth := hroom.depth
  have hcst : x.n * x.n + 1 ≤ w.cst * (x.n * x.n + 1) := Nat.le_mul_of_pos_left _ w.cst_pos
  have hsquare : ((x.n * x.n : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 (by omega)) hcells
  have hU1 : 1 ≤ x.U := hU ▸ Nat.one_le_pow _ _ hn
  push_cast at hbound hsquare
  unfold topBody bodySteps
  -- n := mem[0]
  refine Ends.setToThen (x.n : ℤ) ?_ ⟨safe_cell0 (by omega) hroom.space, ofEnd_cell0 x _⟩
  -- if n ≠ 0
  refine Ends.iteLast (fun h => absurd h (by simp; omega)) (fun _ => ?_)
  -- U := 1
  focus
    ((((first
            | refine Light.Ends.seqSelf ?_
            | refine Light.Ends.skipLast ?_));
        (repeat
            with_unfolding_none
              first
              | refine Light.Ends.seqAssoc ?_
              | refine Light.Ends.skipThen ?_)));
    (refine
        Light.Ends.setToThen
          1
            -- U := U * n, κ times
            
          ?_ ?_ ?_);
    (on_goal -1 =>
        first
        |
          ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
            (first
              | omega
              | ((ring_nf); (omega))))
        | omega
        |
          (simp [] <;>
              first
              | omega
              | ((ring_nf); (omega))));
    (on_goal -1 =>
        (((try have := Light.Std.space_le (by assumption)));
          ((try have := Light.Std.const_le (by assumption)));
          (simp [Light.Limits.Addr, abs_le, -abs_mul, ] <;> omega)));
    (try with_unfolding_none refine Light.Ends.skip ?_)
  -- U := U * n, κ times
  refine Ends.next (4 * κ) ((pow_spec hn 0 _ κ (by rw [← hU]; omega)).mono le_rfl ?_)
  rintro _ rfl
  rw [← hU]
  -- local 3 := n * n
  focus
    ((((first
            | refine Light.Ends.seqSelf ?_
            | refine Light.Ends.skipLast ?_));
        (repeat
            with_unfolding_none
              first
              | refine Light.Ends.seqAssoc ?_
              | refine Light.Ends.skipThen ?_)));
    (refine
        Light.Ends.setToThen
          (x.n * x.n : ℕ)
            -- result := solver(…)
            
          ?_ ?_ ?_);
    (on_goal -1 =>
        first
        |
          ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
            (first
              | omega
              | ((ring_nf); (omega))))
        | omega
        |
          (simp [] <;>
              first
              | omega
              | ((ring_nf); (omega))));
    (on_goal -1 =>
        (((try have := Light.Std.space_le (by assumption)));
          ((try have := Light.Std.const_le (by assumption)));
          (simp [Light.Limits.Addr, abs_le, -abs_mul, ] <;> omega)));
    (try with_unfolding_none refine Light.Ends.skip ?_)
  -- result := solver(…)
  refine Ends.callToThen (hsol.meets _ (w.inst x) (w.fr x) (w.pre x hn hU1)
    (by rw [w.size_eq, w.bound_eq]; exact hroom.solver)) ?_
    ⟨w.safe x lim _ rfl rfl rfl hcells, w.vals x _ rfl rfl rfl⟩ (by omega)
    (by rw [w.size_eq, w.bound_eq]; first
                                    |
                                      ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                        (first
                                          | omega
                                          | ((ring_nf); (omega))))
                                    | omega
                                    |
                                      (simp [] <;>
                                          first
                                          | omega
                                          | ((ring_nf); (omega))))
  intro r μ' hpost
  rw [w.size_eq, w.bound_eq]
  have hanswer := w.post x r μ' hn hpost
  -- for a problem with an output: result := 1
  cases dec
  · exact Ends.set (by simp only [Light.Expr.Safe, Light.Expr.val, Light.Expr.cost, Light.Op.eval,
                          Light.Cond.Holds, Light.Cond.cost, Light.Cond.Safe, Function.update_apply,
                          reduceIte, true_and, and_true, Nat.reduceEqDiff, Nat.cast_ofNat,
                          Nat.cast_zero, Nat.cast_one, ]; omega) (by first
                                                                     |
                                                                       ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                                                             List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                                                         (first
                                                                           | omega
                                                                           | ((ring_nf); (omega))))
                                                                     | omega
                                                                     |
                                                                       (simp [] <;>
                                                                           first
                                                                           | omega
                                                                           | ((ring_nf); (omega)))) (by simpa [Answered] using hanswer)
  · exact Ends.skip (by simpa [Answered] using hanswer)

/-- The run of the outermost procedure on an instance of size 0. -/
theorem body_ends_zero (w : Wrap Q task dec) (P : Program) (p κ : ℕ) (x : Bounded Q) (hn : x.n = 0)
    {need : ℕ → ℕ → Need} {lim : Limits} (hroom : w.Room need x lim) :
    Ends lim (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
      ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ 9 (Answered x dec) := by
  have hbound := hroom.bound
  push_cast at hbound
  unfold topBody
  -- n := mem[0]
  refine Ends.setToThen (x.n : ℤ) ?_ ⟨safe_cell0 (by omega) hroom.space, ofEnd_cell0 x _⟩
  -- if n ≠ 0 … else result := 0 or 1
  refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp [hn]) h)
  have hanswer := w.zero x hn
  cases dec <;>
    exact Ends.set (by simp; omega) (by first
                                        |
                                          ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                            (first
                                              | omega
                                              | ((ring_nf); (omega))))
                                        | omega
                                        |
                                          (simp [] <;>
                                              first
                                              | omega
                                              | ((ring_nf); (omega)))) (by simpa [Answered, verdictOf] using hanswer _)

/-- The outermost call, from the run of its procedure. -/
theorem ends_of_body (w : Wrap Q task dec) {P : Program} {p κ T : ℕ} (x : Bounded Q)
    {need : ℕ → ℕ → Need}
    (h : Ends (w.limits need x) (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
      ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ T (Answered x dec)) :
    Ends (w.limits need x) (P ++ [topBody κ p w.args dec]) 0 (mainStmt P.length)
      ⟨frame [0, 0, 0], memOf ((ofEnd Q).input x)⟩ (T + 4) (Answered x dec) :=
  Ends.call T (by simp) (by simp) (by simp only [limits]; omega)
    (h.mono le_rfl fun _ hσ => by simpa [Answered] using hσ) (by first
                                                                   |
                                                                     ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                                                           List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                                                       (first
                                                                         | omega
                                                                         | ((ring_nf); (omega))))
                                                                   | omega
                                                                   |
                                                                     (simp [] <;>
                                                                         first
                                                                         | omega
                                                                         | ((ring_nf); (omega))))

/-- The limits are polynomial in the size. -/
theorem small (w : Wrap Q task dec) {need : ℕ → ℕ → Need} (hpoly : PolyNeed need) (κ : ℕ) :
    ∃ s k : ℕ, ∀ x : Bounded Q, x.U = x.n ^ κ → Small s k [x.n] (w.limits need x) := by
  obtain ⟨s, k, hpoly⟩ := hpoly
  obtain ⟨r, hr⟩ : ∃ r, r = (κ + 1) * k + κ + 2 := ⟨_, rfl⟩
  refine ⟨s + k + 5 + Nat.size w.cst, r, fun x hU => ?_⟩
  obtain ⟨hword, hcells, hdepth⟩ := hpoly x.n x.U
  have hpos : 1 ≤ x.n + 1 := by omega
  have hneed := polyBound_pow_le s k κ x.n (r := r) (by omega)
  have hsquare : x.n * x.n + 1 ≤ (x.n + 1) ^ r :=
    (by nlinarith : x.n * x.n + 1 ≤ (x.n + 1) ^ 2).trans (Nat.pow_le_pow_right hpos (by omega))
  have hbound : x.n ^ κ ≤ (x.n + 1) ^ r :=
    (Nat.pow_le_pow_left (by omega) κ).trans (Nat.pow_le_pow_right hpos (by omega))
  have hsize : x.n + 1 ≤ (x.n + 1) ^ r := Nat.le_self_pow (by omega) _
  have hfr := w.fr_le x
  rw [← hU] at hneed hbound
  -- `X` bounds the parts that do not come from the solver, `Z ≥ X` those that do
  have hXZ : (x.n + 1) ^ r ≤ 2 ^ (s + k) * (x.n + 1) ^ r := Nat.le_mul_of_pos_left _ (by positivity)
  have hgoal : polyBound (s + k + 5 + Nat.size w.cst) r [x.n] =
      32 * (2 ^ Nat.size w.cst * (2 ^ (s + k) * (x.n + 1) ^ r)) := by
    unfold polyBound
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [pow_add 2 (s + k + 5) (Nat.size w.cst), pow_add 2 (s + k) 5]
    ring
  generalize 2 ^ (s + k) * (x.n + 1) ^ r = Z at *
  generalize (x.n + 1) ^ r = X at *
  -- `Y ≥ Z` takes in the constant of the layout
  have hcst : w.cst * (x.n * x.n + 1) ≤ 2 ^ Nat.size w.cst * Z :=
    Nat.mul_le_mul (Nat.lt_size_self w.cst).le (hsquare.trans hXZ)
  have hZY : Z ≤ 2 ^ Nat.size w.cst * Z := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  generalize 2 ^ Nat.size w.cst * Z = Y at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [limits, hgoal] <;> omega

/-- The compiled program is run within these limits: what the interface to the machine asks for. -/
theorem topSolves (w : Wrap Q task dec) {T : ℕ → ℝ → ℝ} {P : Program} {p : ℕ} {Tn : ℕ → ℕ → ℕ}
    {need : ℕ → ℕ → Need} (hpoly : PolyNeed need) (hsol : _root_.Light.Solves task P p Tn need)
    (hT : ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (Tn n U : ℝ) ≤ T n u) (κ : ℕ) :
    ∃ s k : ℕ, ProgramSolves (ofEnd Q) (P ++ [topBody κ p w.args dec]) P.length dec s k
      (fun x => x.U = x.n ^ κ) fun x => max (T x.n x.U) 0 + w.extra κ := by
  obtain ⟨s, k, hsmall⟩ := w.small hpoly κ
  refine ⟨s, k, fun x hU => ?_⟩
  have hinput : ∀ a ∈ (ofEnd Q).input x, |a| ≤ (w.limits need x).word := fun a ha =>
    (ofEnd_input_le x a ha).trans (by simp only [limits]; omega)
  rcases Nat.eq_zero_or_pos x.n with hn | hn
  · obtain ⟨σ', c, hrun, hc, hanswer⟩ :=
      w.ends_of_body x (w.body_ends_zero P p κ x hn (w.room need x))
    have hc' : (c : ℝ) ≤ w.extra κ := by exact_mod_cast hc.trans (by unfold extra bodySteps; omega)
    exact ⟨w.limits need x, σ', c, hrun, by linarith [le_max_right (T x.n x.U) 0], hinput,
      hsmall x hU, hanswer⟩
  · obtain ⟨σ', c, hrun, hc, hanswer⟩ :=
      w.ends_of_body x (w.body_ends hsol κ x hn hU (w.room need x))
    have hc' : (c : ℝ) ≤ (Tn x.n x.U : ℝ) + w.extra κ := by
      exact_mod_cast hc.trans (by unfold extra; omega)
    have hTn := hT x.n x.U x.U hn (hU ▸ Nat.one_le_pow _ _ hn) le_rfl
    exact ⟨w.limits need x, σ', c, hrun, by linarith [le_max_left (T x.n x.U) 0], hinput,
      hsmall x hU, hanswer⟩

/-- **If the task is solved in time T, the problem is solved on the word RAM within a constant times
T.** -/
theorem realized_sourceProof (w : Wrap Q task dec) {T : ℕ → ℝ → ℝ} (h : SolvedIn task T) : Realized Q T := by
  obtain ⟨P, p, Tn, need, hpoly, hsol, hT⟩ := h
  intro κ
  obtain ⟨s, k, htop⟩ := w.topSolves hpoly hsol hT κ
  refine ⟨_, _, (timeConst (P ++ [topBody κ p w.args dec]) dec : ℝ) * (w.extra κ + 1),
    by positivity,
    (solves_of_programSolves htop (r := 1) fun x => by simp).mono le_rfl (fun _ hx => hx)
      fun x _ => ?_⟩
  -- `K (T + E) + K ≤ K (E + 1) T + K (E + 1)` for `K, E, T ≥ 0`
  have hT0 : (0 : ℝ) ≤ max (T x.n x.U) 0 := le_max_right _ _
  have hK : (0 : ℝ) ≤ (timeConst (P ++ [topBody κ p w.args dec]) dec : ℝ) := by positivity
  have hE : (0 : ℝ) ≤ (w.extra κ : ℝ) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hK hE) hT0]

end Wrap

end Light

end
end




/-! ===== BX_Defs ===== -/

/-!
# BddExp3SUM.lemma_7 — shared definitions (program text, tasks, time and need)

Interface file for the three sub-lemmas of `Sol_BX_lemma_7.lean`.  Everything here is a
definition; nothing is left open.  See `~/Developer/Prove2Me/docs/investigations/bddexp3sum_lemma7_plan.md`.

* `thinT N D w`       : monotone envelope of the time of `allInstancesF` (sup over `w' ≤ w`).
* `DupPre`, `dupThinTask` : the thin product task **with repeated positions allowed**, plus a
  zero table of `N*N` cells at the free pointer.
* `dupBody`           : procedure number `programF.length`: dedup the positions, call
  `allInstancesF` (procedure 74 of `programF`) on the distinct ones, scatter the answers back.
* `topBodyBX κ`       : procedure number `programF.length + 1`: read `N, D, w` from cells 0,1,2,
  compute `U = N^κ` and the addresses of the input layout of `ThinProduct`, call `dupBody`.
* `bxProgram κ = (programF ++ [dupBody]) ++ [topBodyBX κ]`.
* `bxProb`, `bxDom κ` : the word-RAM problem (params `[N + w]`, so the word size is
  `b (log₂ (N + w) + 1)`) and the domain (hypotheses of lemma_7).
-/

set_option autoImplicit false

open Light Light.Filter Light.Sec4 ThreeSumApsp

namespace Sol_BX_L7

/-! ## Time of `allInstancesF`, made monotone in `w` -/

/-- `max_{w' ≤ w} allInstancesTimeF cShared30 [N, D, w', 1]`.  (`allInstancesTimeF` ignores its
last parameter `U`, so `allInstancesTimeF c [N, D, w', U] = allInstancesTimeF c [N, D, w', 1]` by
`rfl`/`simp [allInstancesTimeF]`.) -/
noncomputable def thinT (N D w : ℕ) : ℕ :=
  (Finset.range (w + 1)).sup fun w' => allInstancesTimeF cShared30 [N, D, w', 1]

/-! ## The thin product with repeated positions -/

/-- `ThinInst.Pre` without `nodup`, plus: the `N * N` cells from the free pointer `fr` are 0
(the lazily initialised table of the deduplication). -/
structure DupPre (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  N_pos : 1 ≤ x.N
  D_pos : 1 ≤ x.D
  U_pos : 1 ≤ x.U
  lenX : x.X.length = x.N * x.D
  lenY : x.Y.length = x.D * x.N
  lenWI : x.WI.length = x.w
  lenWJ : x.WJ.length = x.w
  segX : Seg μ x.x x.X
  segY : Seg μ x.y x.Y
  segWI : SegN μ x.wi x.WI
  segWJ : SegN μ x.wj x.WJ
  leX : AbsLe x.X x.U
  leY : AbsLe x.Y x.U
  ltWI : ∀ i ∈ x.WI, i < x.N
  ltWJ : ∀ j ∈ x.WJ, j < x.N
  belowX : x.x + x.N * x.D ≤ fr
  belowY : x.y + x.D * x.N ≤ fr
  belowWI : x.wi + x.w ≤ fr
  belowWJ : x.wj + x.w ≤ fr
  belowOut : x.out + x.w ≤ fr
  apartX : Apart x.out x.w x.x (x.N * x.D)
  apartY : Apart x.out x.w x.y (x.D * x.N)
  apartWI : Apart x.out x.w x.wi x.w
  apartWJ : Apart x.out x.w x.wj x.w
  /-- The table: `N * N` zero cells from `fr`. -/
  zero : ∀ i < x.N * x.N, μ (fr + i) = 0

/-- The task solved by `dupBody`: as `thinTask`, but positions may repeat.  Same arguments, same
parameters, same post-condition. -/
def dupThinTask : TaskN where
  Inst := ThinInst
  pars x := [x.N, x.D, x.w, x.U]
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre := DupPre
  Post x μ fr _ μ' := Seg μ' x.out (thinOut x.N x.D x.X x.Y x.WI x.WJ) ∧ KeptBut μ μ' fr x.out x.w

/-- Time of `dupBody`: the call of `allInstancesF` on at most `w` distinct positions, plus `C` steps
per position (two loops) and `C` more. -/
noncomputable def dupTime (C : ℕ) : List ℕ → ℕ
  | [N, D, w, _] => thinT N D w + C * (w + 1)
  | _ => 0

/-- Need of `dupBody`: that of `allInstancesF` (which does not depend on `w`), plus the table and
the three arrays `WI'`, `WJ'`, `out'` (`N*N + 3w` cells below the inner free pointer), plus one
level of calls. -/
noncomputable def dupNeed : List ℕ → Need
  | [N, D, w, U] =>
    ⟨(allInstancesNeedF [N, D, w, U]).word,
      N * N + 3 * w + (allInstancesNeedF [N, D, w, U]).cells,
      (allInstancesNeedF [N, D, w, U]).depth + 1⟩
  | _ => ⟨0, 0, 0⟩

/-! ## The program text -/

/-- dup(N, D, w, U, x, y, wi, wj, out, fr).  Locals: 0..9 the arguments (`ThinArg`), 10 the loop
counter `a`, 11 the number `cnt` of distinct positions so far, 12 the table cell
`fr + WI[a] * N + WJ[a]`, 13 `WI' = fr + N*N`, 14 `WJ' = WI' + w`, 15 `out' = WJ' + w`,
16 `fr' = out' + w`, 17 the (ignored) result of the inner call.

The table cell of a position holds 0 if it has not been seen, else its index in `WI'/WJ'` plus 1.
1. dedup loop over `a < w`: if `T[p] = 0`, append `(WI[a], WJ[a])` to `WI'/WJ'`, `cnt += 1`,
   `T[p] := cnt`;
2. `allInstancesF(N, D, cnt, U, x, y, WI', WJ', out', fr')`;
3. scatter loop over `a < w`: `out[a] := out'[T[p] - 1]`. -/
def dupBody : Stmt :=
  .seq (.set 13 (.op .add (v 9) (.op .mul (v 0) (v 0)))) <|
  .seq (.set 14 (.op .add (v 13) (v 2))) <|
  .seq (.set 15 (.op .add (v 14) (v 2))) <|
  .seq (.set 16 (.op .add (v 15) (v 2))) <|
  .seq (.set 11 (k 0)) <|
  .seq (Stmt.for 10 (v 2)
    (.seq (.set 12 (.op .add (.op .add (v 9) (.op .mul (M (.op .add (v 6) (v 10))) (v 0)))
                      (M (.op .add (v 7) (v 10)))))
      (.ite (.eq (M (v 12)) (k 0))
        (.seq (.store (.op .add (v 13) (v 11)) (M (.op .add (v 6) (v 10)))) <|
         .seq (.store (.op .add (v 14) (v 11)) (M (.op .add (v 7) (v 10)))) <|
         .seq (.set 11 (.op .add (v 11) (k 1)))
              (.store (v 12) (v 11)))
        .skip))) <|
  .seq (.call Proc.allInstancesF [v 0, v 1, v 11, v 3, v 4, v 5, v 13, v 14, v 15, v 16] 17)
    (Stmt.for 10 (v 2)
      (.seq (.set 12 (.op .add (.op .add (v 9) (.op .mul (M (.op .add (v 6) (v 10))) (v 0)))
                        (M (.op .add (v 7) (v 10)))))
        (.store (.op .add (v 8) (v 10)) (M (.op .sub (.op .add (v 15) (M (v 12))) (k 1))))))

/-- The outermost procedure (run by `mainStmt (programF.length + 1)` on the frame `[0, 0]`).
Locals: 1 `N` (cell 0), 2 `U = N^κ` (by `powStmt κ`, as `topBody`), 3 `D` (cell 1), 4 `w` (cell 2),
5 `y = 3 + N*D`, 6 `wi = y + D*N`, 7 `wj = wi + w`, 8 `out = wj + w`, 9 `fr = out + w`
(= the length of the input `N :: ThinProduct.input x`, so `out` is where the output must go),
10 the ignored result.  `X` is at address 3. -/
noncomputable def topBodyBX (κ : ℕ) : Stmt :=
  .seq (.set 1 (M (k 0))) <|
  .seq (.set 2 (k 1)) <|
  .seq (powStmt κ) <|
  .seq (.set 3 (M (k 1))) <|
  .seq (.set 4 (M (k 2))) <|
  .seq (.set 5 (.op .add (k 3) (.op .mul (v 1) (v 3)))) <|
  .seq (.set 6 (.op .add (v 5) (.op .mul (v 3) (v 1)))) <|
  .seq (.set 7 (.op .add (v 6) (v 4))) <|
  .seq (.set 8 (.op .add (v 7) (v 4))) <|
  .seq (.set 9 (.op .add (v 8) (v 4)))
    (.call programF.length [v 1, v 3, v 4, v 2, k 3, v 5, v 6, v 7, v 8, v 9] 10)

/-- The whole light program: `programF`, then `dupBody` (number `programF.length`), then
`topBodyBX κ` (number `programF.length + 1`). -/
noncomputable def bxProgram (κ : ℕ) : Program := (programF ++ [dupBody]) ++ [topBodyBX κ]

/-! ## The problem on the word RAM -/

/-- An instance of lemma_7: the size `N` and a `ThinInstance N`. -/
structure BXInst where
  N : ℕ
  x : BddExp3SUM.ThinInstance N

/-- The word-RAM problem.  `params = [N + w]`, so `Admissible b params W ↔ b (log₂(N+w) + 1) ≤ W`.
The input is exactly what `ThinProduct.SolvedBy` loads (`N` in cell 0, then `ThinProduct.input`).
The verdict must be `true` (`ThinProduct.yes = True`). -/
def bxProb : ThreeSumApsp.WordRam.Problem where
  Inst := BXInst
  params z := [z.N + z.x.w]
  input z := (z.N : ℤ) :: BddExp3SUM.ThinProduct.input (n := z.N) z.x
  IsAnswer z verdict out := verdict = true ∧ BddExp3SUM.ThinProduct.output (n := z.N) z.x out

/-- The hypotheses of lemma_7 on an instance, for the exponent `κ`. -/
def bxDom (κ : ℕ) (z : BXInst) : Prop :=
  1 ≤ z.x.D ∧ z.x.D ^ 18 ≤ z.N ∧ (∀ i t, (z.x.X i t).natAbs ≤ z.N ^ κ) ∧
    (∀ t j, (z.x.Y t j).natAbs ≤ z.N ^ κ)

/-! ## The three sub-lemmas, as propositions -/

/-- **(A) time.**  The envelope of the time of `allInstancesF` is `O(N²/D^0.063 + w D^0.437)` when
`1 ≤ D` and `D^18 ≤ N`. -/
def TimeBound : Prop :=
  ∃ K : ℝ, ∀ N D w : ℕ, 1 ≤ D → D ^ 18 ≤ N →
    (thinT N D w : ℝ) ≤ K * ((N : ℝ) ^ 2 / (D : ℝ) ^ ((63 : ℝ) / 1000) +
      w * (D : ℝ) ^ ((437 : ℝ) / 1000))

/-- **(B1) dedup procedure.**  `dupBody` solves `dupThinTask` within `dupTime C`, with need
`dupNeed`. -/
def DupSolves : Prop :=
  ∃ C : ℕ, SolvesN dupThinTask (programF ++ [dupBody]) programF.length (dupTime C) dupNeed

/-- **(B2) top procedure.**  From (B1): the light program solves `bxProb` on `bxDom κ`, within
`thinT + C' (w + 1)` steps, in polynomial limits. -/
def TopSolves : Prop :=
  ∀ κ C : ℕ, SolvesN dupThinTask (programF ++ [dupBody]) programF.length (dupTime C) dupNeed →
    ∃ s k C' : ℕ, ProgramSolves bxProb (bxProgram κ) (programF.length + 1) false s k (bxDom κ)
      fun z => (thinT z.N z.x.D z.x.w : ℝ) + C' * (z.x.w + 1)

end Sol_BX_L7


/-! ===== BX_A ===== -/
/-! # (A) time bound for BddExp3SUM.lemma_7

Body below the imports (up to the `BX_A` section) is copied verbatim from the ACCEPTED solution of
`Light.Filter.claim_lopCountF` (submission 51c4c6af…, `Solutions/ref/claim_lopCountF.lean`); its
final theorem was renamed `lopCountF_solution_test` (delete it, and anything not needed for
`Light.Filter.allInstancesTimeF_le`, if you like).  It provides
`Light.Filter.allInstancesTimeF_le (c) : ∃ C, ∀ N D₀ w U, 1 ≤ D₀ → D₀^1249 ≤ N^71 →
   allInstancesTimeF c [N, D₀, w, U] ≤ C * (w * queryBoundF D₀ + preBoundF N D₀)`.
-/

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
-- Generated by skeleton subtraction from the ThreeSumApsp library at commit 7c34437be804.


set_option maxHeartbeats 1000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
-- Source module: ThreeSumApsp.Util.List
@[expose] public section

namespace List

variable {α β : Type*}

/-- The sum of the table `f 0, …, f (n - 1)` is the sum over `Finset.range n`. For a sum over
`Fin n` go on with `Finset.sum_range`. -/
theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i :=
  rfl

section

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

end

/-- How often a value occurs among the first `i` values of a function on `Fin n`. -/
theorem count_take_ofFn [DecidableEq α] {n : ℕ} (f : Fin n → α) (a : α) (i : ℕ) :
    ((List.ofFn f).take i).count a =
      (Finset.univ.filter fun j : Fin n => (j : ℕ) < i ∧ f j = a).card := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.ofFn_succ, List.take_succ_cons, List.count_cons, ih, Finset.card_filter,
        Finset.card_filter, Fin.sum_univ_succ, add_comm]
      simp

/-- How often a value occurs in the table of a function on `Fin n`. -/
theorem count_ofFn [DecidableEq α] {n : ℕ} (f : Fin n → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter fun i => f i = a).card := by
  simpa [List.take_of_length_le] using count_take_ofFn f a n

section Sorted

variable [LinearOrder α]

end Sorted

end List

namespace ThreeSumApsp

variable {α β : Type*}

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Util.Ceil
public section

namespace Nat

/-- `a ⌈/⌉ b ≤ k` says that `k` pieces of size `b` cover `a`. Mathlib's `ceilDiv_le_iff_le_mul` has
`b * k` on the right. -/
theorem ceilDiv_le_iff {a b k : ℕ} (hb : 0 < b) : a ⌈/⌉ b ≤ k ↔ a ≤ k * b := by
  rw [ceilDiv_le_iff_le_mul hb, Nat.mul_comm]

/-- The ceiling of the real quotient of two natural numbers, in natural numbers. -/
theorem ceil_div_eq_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) : ⌈(a : ℝ) / (b : ℝ)⌉₊ = a ⌈/⌉ b := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.2 hb), ceilDiv_le_iff hb]
  exact_mod_cast Iff.rfl

end Nat

namespace Real

end Real

namespace ThreeSumApsp

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Util.Log
@[expose] public section

namespace Real

/-- `log 9 = 2 log 3`. -/
theorem log_nine : log 9 = 2 * log 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]

end Real

namespace ThreeSumApsp

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Util.Counting
public section

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product that takes the value `a` on `S` and `b` elsewhere. -/
theorem prod_ite_mem_const {M : Type*} [CommMonoid M] (S : Finset ι) (a b : M) :
    (∏ i, if i ∈ S then a else b) = a ^ #S * b ^ (Fintype.card ι - #S) := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_not,
    filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl]

variable {α : Type*} [Fintype α]

/-- The number of functions `f` with `f i ∈ A i` whose set of places with `p` is exactly `S`: choose
a value with `p` at each place of `S` and one without `p` at every other place. -/
theorem card_pi_places_eq [DecidableEq α] (A : ι → Finset α) (p : α → Prop) [DecidablePred p]
    (S : Finset ι) :
    #{f : ι → α | (∀ i, f i ∈ A i) ∧ ({i | p (f i)} : Finset ι) = S} =
      ∏ i, if i ∈ S then #{a ∈ A i | p a} else #{a ∈ A i | ¬ p a} := by
  have hmem (i : ι) (x : α) : (x ∈ if i ∈ S then {a ∈ A i | p a} else {a ∈ A i | ¬ p a}) ↔
      x ∈ A i ∧ (p x ↔ i ∈ S) := by
    split_ifs with hi <;> simp [hi]
  simp_rw [← apply_ite Finset.card, ← Fintype.card_piFinset]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hmem, forall_and,
    Finset.ext_iff]

/-- The number of functions `f` with `f i ∈ A i` that have `p` at exactly `k` places, as a sum over
the possible sets of these places. -/
theorem card_pi_places_card [DecidableEq α] (A : ι → Finset α) (p : α → Prop) [DecidablePred p]
    (k : ℕ) :
    #{f : ι → α | (∀ i, f i ∈ A i) ∧ #{i | p (f i)} = k} =
      ∑ S ∈ powersetCard k (univ : Finset ι),
        ∏ i, if i ∈ S then #{a ∈ A i | p a} else #{a ∈ A i | ¬ p a} := by
  rw [card_eq_sum_card_fiberwise (f := fun f : ι → α => ({i | p (f i)} : Finset ι))
    (t := powersetCard k (univ : Finset ι))
    fun f hf => mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hf).2.2⟩)]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_pi_places_eq, filter_filter]
  exact congrArg card (filter_congr fun f _ =>
    ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ (mem_powersetCard.1 hS).2⟩, h.2⟩⟩)

/-- The number of functions `ι → α` that have `p` at exactly `k` places. -/
theorem card_places_card (p : α → Prop) [DecidablePred p] (k : ℕ) :
    #{f : ι → α | #{i | p (f i)} = k} =
      (Fintype.card ι).choose k * (#{a | p a} ^ k * #{a | ¬ p a} ^ (Fintype.card ι - k)) := by
  classical
  have h := card_pi_places_card (ι := ι) (fun _ => (univ : Finset α)) p k
  simp only [mem_univ, implies_true, true_and] at h
  rw [h, sum_congr rfl fun S hS => by
    rw [prod_ite_mem_const, (mem_powersetCard.1 hS).2], sum_const, card_powersetCard, card_univ,
    smul_eq_mul]

end Finset
end
end

section
-- Source module: ThreeSumApsp.Programs.Sec3.Corollary15_16.CountAndDetect
@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

namespace LopHosts

/-- One more parameter with the value 1 costs a factor `2^e`. -/
theorem polyBound_snoc_one (s e : ℕ) (ps : List ℕ) :
    polyBound s e (ps ++ [1]) = polyBound (s + e) e ps := by
  simp only [polyBound, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one,
    mul_pow, pow_add]
  norm_num
  ring

/-- A solver of the thin matrix product solves #Lop-AE-SparseTri. -/
theorem solvesN_count_of_thin {P : Program} {p : ℕ} {Tn : List ℕ → ℕ} {need : List ℕ → Light.Need}
    (h : SolvesN thinTask P p Tn need) :
    SolvesN lopCountTask P p (fun ps => Tn (ps ++ [1])) fun ps => need (ps ++ [1]) := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body, hp, fun R lim d x μ fr hpre hok => ?_⟩
  obtain ⟨h1, -, h3⟩ := hpre
  have hpars : thinTask.pars x = lopCountTask.pars x ++ [1] := by
    simp only [thinTask, lopCountTask, List.cons_append, List.nil_append]
    rw [h3]
  have hrun := hb R lim d x μ fr h1 (hpars ▸ hok)
  rwa [hpars] at hrun

/-- A polynomially bounded need stays so when a parameter is fixed to 1. -/
theorem polyNeedN_snoc_one {need : List ℕ → Light.Need} (h : PolyNeedN need) :
    PolyNeedN fun ps => need (ps ++ [1]) := by
  obtain ⟨s, e, h⟩ := h
  refine ⟨s + e, e, fun ps => ?_⟩
  rw [← polyBound_snoc_one]
  exact h _

end LopHosts

open LopHosts

/-- **Counting common neighbours is a thin matrix product** (Section 3.1). -/
theorem claim_lopCountFromThinProduct : Claim.LopCountFromThinProduct lightModel := by
  refine ⟨0, fun T hT => ?_⟩
  obtain ⟨P, p, Tn, need, hneed, hsol, htime⟩ := hT
  refine ⟨P, p, _, _, polyNeedN_snoc_one hneed, solvesN_count_of_thin hsol,
    fun n D w w' hn hD hw => ?_⟩
  have := htime n D w w' 1 1 hn hD le_rfl hw (by norm_num)
  simpa using this

namespace LopArgs

end LopArgs

namespace LopHosts

end LopHosts

open LopHosts

end Light.Sec3
end
end

section
-- Source module: ThreeSumApsp.Util.Digits
@[expose] public section

namespace ThreeSumApsp

variable {α : Type} {b : ℕ} (e : α ≃ Fin b)

section

variable {α : Type} {b : ℕ} (e : α ≃ Fin b) {n : ℕ}

theorem length_digitsStr (u : Fin n → α) : (digitsStr e u).length = n := List.length_ofFn

theorem digitsStr_lt (u : Fin n → α) : ∀ d ∈ digitsStr e u, d < b := by
  intro d hd
  obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp hd
  exact (e _).isLt

theorem digitsStr_injective : Function.Injective (digitsStr e : (Fin n → α) → List ℕ) :=
  fun _ _ h => funext fun ℓ => e.injective (Fin.ext (congrFun (List.ofFn_injective h) ℓ))

/-- Every list of n digits below b is the list of digits of a string. -/
theorem exists_digitsStr (l : List ℕ) (hl : l.length = n) (hd : ∀ d ∈ l, d < b) :
    ∃ u : Fin n → α, digitsStr e u = l := by
  subst hl
  refine ⟨fun ℓ => e.symm ⟨l[ℓ], hd _ (List.getElem_mem _)⟩, ?_⟩
  simp only [digitsStr, Equiv.apply_symm_apply]
  exact List.ofFn_getElem

/-- The digit at a level. -/
theorem getD_digitsStr (u : Fin n → α) (ℓ : Fin n) : (digitsStr e u).getD ℓ 0 = e (u ℓ) := by
  simp [digitsStr, List.getD_eq_getElem?_getD]

/-- A list with n members and the right digit at every level is the list of digits of the
string. -/
theorem digitsStr_eq_of_getD (u : Fin n → α) {l : List ℕ} (hl : l.length = n)
    (h : ∀ ℓ : Fin n, l.getD ℓ 0 = e (u ℓ)) : digitsStr e u = l := by
  refine List.ext_getElem (by rw [length_digitsStr, hl]) fun i hi _ => ?_
  rw [length_digitsStr] at hi
  rw [← List.getD_eq_getElem l 0, h ⟨i, hi⟩]
  simp only [digitsStr, List.getElem_ofFn]

end

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Sec2.Orders
public section

open Finset

namespace ThreeSumApsp

/-- One term is `P₀`. -/
private theorem card_term_P0 : (univ.filter fun lam : Term => lam = Term.P0).card = 1 := by decide

/-- Nine terms are different from `P₀`. -/
private theorem card_term_ne_P0 : (univ.filter fun lam : Term => ¬ lam = Term.P0).card = 9 := by
  decide

/-- Membership in the set of levels at which a leaf chooses `P₀`. -/
@[simp]
theorem mem_P0Levels {L : ℕ} {τ : Leaf L} {ℓ : Fin L} : ℓ ∈ P0Levels τ ↔ τ ℓ = Term.P0 := by
  simp [P0Levels]

/-- A leaf has order `d` exactly if it chooses `P₀` at `m - d` levels. -/
theorem order_eq_iff {L : ℕ} (m d : ℕ) (τ : Leaf L) :
    ThreeSumApsp.order m τ = d ↔ (P0Levels τ).card + d = m := by
  unfold ThreeSumApsp.order
  omega

/-- Section 2.4.3: "The total number of leaves of order d in the entire recursion tree is
β_d := binom(L, m-d) 9^{L-m+d}".

NOTE.  `d ≤ m` and `m ≤ L` are left implicit in the paper. -/
theorem card_filter_order_eq {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd : d ≤ m) :
    (univ.filter fun τ : Leaf L => ThreeSumApsp.order m τ = d).card = beta L m d := by
  -- The leaves of order `d` are the strings of terms with `P₀` at exactly `m - d` levels.
  have hsort : (univ.filter fun τ : Leaf L => ThreeSumApsp.order m τ = d)
      = univ.filter fun τ : Leaf L => (univ.filter fun ℓ => τ ℓ = Term.P0).card = m - d := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, order_eq_iff]
    unfold P0Levels
    omega
  rw [hsort, Finset.card_places_card (fun lam : Term => lam = Term.P0) (m - d), card_term_P0,
    card_term_ne_P0, one_pow, one_mul, Fintype.card_fin, beta,
    show L - (m - d) = L - m + d by omega]

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Sec4.Boxes
@[expose] public section

open Finset

namespace ThreeSumApsp

variable {L : ℕ}

/-- Membership in the set of star levels of a cube. -/
@[simp]
theorem Cube.mem_starLevels {π : Cube L} {ℓ : Fin L} :
    ℓ ∈ Cube.starLevels π ↔ π ℓ = CubeSymbol.star := by
  simp [Cube.starLevels]

/-- Membership in the set of levels at which a cube has `P₀`. -/
@[simp]
theorem Cube.mem_P0Levels {π : Cube L} {ℓ : Fin L} :
    ℓ ∈ Cube.P0Levels π ↔ π ℓ = CubeSymbol.term Term.P0 := by
  simp [Cube.P0Levels]

/-- No level of a cube has both a star and `P₀`. -/
theorem Cube.disjoint_starLevels_P0Levels (π : Cube L) :
    Disjoint (Cube.starLevels π) (Cube.P0Levels π) := by
  rw [disjoint_left]
  intro ℓ hstar hP0
  rw [Cube.mem_starLevels] at hstar
  rw [Cube.mem_P0Levels, hstar] at hP0
  cases hP0

/-- The stars of `Cube.starAt F τ` are at the levels of `F`. -/
@[simp]
theorem Cube.starLevels_starAt (F : Finset (Fin L)) (τ : Leaf L) :
    Cube.starLevels (Cube.starAt F τ) = F := by
  ext ℓ
  by_cases h : ℓ ∈ F <;> simp [Cube.starAt, h]

/-- The symbols `P₀` of `Cube.starAt F τ` are at the levels outside `F` at which `τ` chooses `P₀`.
-/
@[simp]
theorem Cube.P0Levels_starAt (F : Finset (Fin L)) (τ : Leaf L) :
    Cube.P0Levels (Cube.starAt F τ) = ThreeSumApsp.P0Levels τ \ F := by
  ext ℓ
  by_cases h : ℓ ∈ F <;> simp [Cube.starAt, h]

/-- If `τ` chooses `P₀` at the levels of `F`, then replacing the stars of `Cube.starAt F τ` with
`P₀` gives back `τ`. -/
theorem Cube.starsToP0_starAt {F : Finset (Fin L)} {τ : Leaf L}
    (h : F ⊆ ThreeSumApsp.P0Levels τ) :
    Cube.starsToP0 (Cube.starAt F τ) = τ := by
  funext ℓ
  unfold Cube.starsToP0 Cube.starAt
  split_ifs with hℓ
  · exact (ThreeSumApsp.mem_P0Levels.1 (h hℓ)).symm
  · rfl

/-- A cube is the leaf obtained by replacing its stars with `P₀`, with stars at the star levels of
the cube. -/
theorem Cube.starAt_starLevels_starsToP0 (π : Cube L) :
    Cube.starAt (Cube.starLevels π) (Cube.starsToP0 π) = π := by
  funext ℓ
  unfold Cube.starAt Cube.starsToP0
  cases h : π ℓ <;> simp [h]

/-- The leaf obtained by replacing the stars of a cube with `P₀` chooses `P₀` where the cube has a
star or `P₀`. -/
theorem P0Levels_starsToP0 (π : Cube L) :
    P0Levels (Cube.starsToP0 π) = Cube.starLevels π ∪ Cube.P0Levels π := by
  ext ℓ
  rw [mem_P0Levels, mem_union, Cube.mem_starLevels, Cube.mem_P0Levels]
  unfold Cube.starsToP0
  cases h : π ℓ <;> simp

/-- Proof of Lemma 29: the leaf obtained by replacing the stars of a cube with `P₀` chooses `P₀` at
as many levels as the cube has symbols `P₀` or stars. -/
theorem card_P0Levels_starsToP0 (π : Cube L) :
    (P0Levels (Cube.starsToP0 π)).card = (Cube.starLevels π).card + (Cube.P0Levels π).card := by
  rw [P0Levels_starsToP0, card_union_of_disjoint (Cube.disjoint_starLevels_P0Levels π)]

/-- The `k` lowest levels of `S` are levels of `S`. -/
theorem lowest_subset (k : ℕ) (S : Finset (Fin L)) : lowest k S ⊆ S :=
  filter_subset _ _

/-- Membership in the set of the `k` lowest levels of `S`. -/
private lemma mem_lowest {k : ℕ} {S : Finset (Fin L)} {ℓ : Fin L} :
    ℓ ∈ lowest k S ↔ ℓ ∈ S ∧ (S.filter fun ℓ' => ℓ' < ℓ).card < k := by
  simp [lowest]

/-- The number of levels of `S` below a level of `S` grows strictly with the level. -/
private lemma card_below_strictMonoOn (S : Finset (Fin L)) :
    StrictMonoOn (fun ℓ => (S.filter fun x => x < ℓ).card) S := by
  intro ℓ hℓ ℓ' _ hlt
  refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · exact mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hlt⟩
  · exact lt_irrefl ℓ (mem_filter.1 (hsub (mem_filter.2 ⟨hℓ, hlt⟩))).2

/-- Each of the `k` lowest levels of `S` is below every other level of `S`. -/
theorem lowest_lt {k : ℕ} {S : Finset (Fin L)} {ℓ ℓ' : Fin L} (hℓ : ℓ ∈ lowest k S)
    (hℓ' : ℓ' ∈ S \ lowest k S) : ℓ < ℓ' := by
  obtain ⟨hS, hbelow⟩ := mem_lowest.1 hℓ
  obtain ⟨hS', hnot⟩ := mem_sdiff.1 hℓ'
  -- otherwise `ℓ' ≤ ℓ` would have at most as many levels of `S` below it as `ℓ`, fewer than `k`
  by_contra hlt
  exact hnot (mem_lowest.2
    ⟨hS', ((card_below_strictMonoOn S).monotoneOn hS' hS (not_lt.1 hlt)).trans_lt hbelow⟩)

/-- The numbers of levels of `S` below the levels of `S` are `0, …, |S| - 1`. -/
private lemma image_card_below (S : Finset (Fin L)) :
    (S.image fun ℓ => (S.filter fun x => x < ℓ).card) = range S.card := by
  refine eq_of_subset_of_card_le (fun n hn => ?_) ?_
  · obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 hn
    exact mem_range.2
      (card_lt_card ⟨filter_subset _ _, fun hsub => lt_irrefl ℓ (mem_filter.1 (hsub hℓ)).2⟩)
  · rw [card_image_of_injOn (card_below_strictMonoOn S).injOn, card_range]

/-- The set of the `k` lowest levels of `S` has `min k |S|` elements. -/
theorem card_lowest (k : ℕ) (S : Finset (Fin L)) : (lowest k S).card = min k S.card := by
  -- The map from a level to the number of levels of `S` below it is injective on `S`, its image is
  -- `{0, …, |S| - 1}`, and by definition `lowest k S` is the preimage of the numbers below `k`.
  have hinj := (card_below_strictMonoOn S).injOn.mono (coe_subset.2 (lowest_subset k S))
  have hrange : ((range S.card).filter fun n => n < k) = range (min k S.card) := by
    ext n
    simp only [mem_filter, mem_range, lt_min_iff, and_comm]
  rw [← card_image_of_injOn hinj, ← card_range (min k S.card), ← hrange, ← image_card_below,
    filter_image]
  rfl

/-- The stars of `starLowest e τ` are at the `e` lowest levels at which `τ` chooses `P₀`. -/
theorem starLevels_starLowest (e : ℕ) (τ : Leaf L) :
    Cube.starLevels (starLowest e τ) = lowest e (P0Levels τ) :=
  Cube.starLevels_starAt _ τ

/-- The symbols `P₀` of `starLowest e τ` are at the other levels at which `τ` chooses `P₀`. -/
theorem P0Levels_starLowest (e : ℕ) (τ : Leaf L) :
    Cube.P0Levels (starLowest e τ) = P0Levels τ \ lowest e (P0Levels τ) :=
  Cube.P0Levels_starAt _ τ

/-- Replacing the stars of `starLowest e τ` with `P₀` gives back `τ`. -/
theorem starsToP0_starLowest (e : ℕ) (τ : Leaf L) : Cube.starsToP0 (starLowest e τ) = τ :=
  Cube.starsToP0_starAt (lowest_subset _ _)

/-- Section 4.2: "By (ii), a box is obtained from a leaf of order at least t by replacing its e
lowest symbols P₀ (rather than an arbitrary subset of them) by stars." The leaf is
`Cube.starsToP0 π`, and only condition (ii) is used. -/
theorem eq_starLowest_starsToP0 (π : Cube L)
    (h : ∀ ℓ ∈ Cube.starLevels π, ∀ ℓ' ∈ Cube.P0Levels π, ℓ < ℓ') :
    π = starLowest (Cube.starLevels π).card (Cube.starsToP0 π) := by
  have hlow : Cube.starLevels π =
      lowest (Cube.starLevels π).card (P0Levels (Cube.starsToP0 π)) := by
    refine eq_lowest_of_lt ?_ fun ℓ hℓ ℓ' hℓ' => h ℓ hℓ ℓ' ?_
    · rw [P0Levels_starsToP0]
      exact subset_union_left
    · rw [P0Levels_starsToP0, mem_sdiff, mem_union] at hℓ'
      tauto
  rw [starLowest, ← hlow, Cube.starAt_starLevels_starsToP0]

/-- The converse: replacing the `e` lowest symbols `P₀` of a leaf with at most `m - t` symbols `P₀`
by stars gives a box. -/
theorem isBox_starLowest (m t e : ℕ) (τ : Leaf L) (hτ : (P0Levels τ).card ≤ m - t) :
    IsBox m t (starLowest e τ) := by
  rw [IsBox, ← card_P0Levels_starsToP0, starsToP0_starLowest, starLevels_starLowest,
    P0Levels_starLowest]
  exact ⟨hτ, fun ℓ hℓ ℓ' hℓ' => lowest_lt hℓ hℓ'⟩

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Sec4.Lemma29
public section

open Finset

namespace ThreeSumApsp

/-- Membership in the set of all boxes. -/
@[simp]
theorem mem_boxes {L m t : ℕ} {π : Cube L} : π ∈ ThreeSumApsp.boxes L m t ↔ IsBox m t π := by
  simp [ThreeSumApsp.boxes]

/-- Membership in the set of the boxes with `e` stars. -/
@[simp]
theorem mem_boxesWithStars {L m t e : ℕ} {π : Cube L} :
    π ∈ boxesWithStars L m t e ↔ IsBox m t π ∧ (Cube.starLevels π).card = e := by
  simp [boxesWithStars, ThreeSumApsp.boxes]

/-- For `f ≤ m ≤ L`, the number of leaves that choose `P₀` at exactly `f` levels is `β_{m-f}`
(Section 2.4.3). -/
private lemma card_leaves_P0 {L m f : ℕ} (hmL : m ≤ L) (hf : f ≤ m) :
    (univ.filter fun τ : Leaf L => (P0Levels τ).card = f).card = beta L m (m - f) := by
  rw [← card_filter_order_eq hmL (m - f) (Nat.sub_le _ _)]
  congr 1
  ext τ
  rw [mem_filter, mem_filter, ThreeSumApsp.order]
  simp only [mem_univ, true_and]
  omega

/-- Proof of Lemma 29, "The count": "There are hence (f+1) binom(L, f) 9^{L-f} = (f+1) β_{m-f} such
boxes", namely boxes with `f` symbols `P₀` or stars, for `f ≤ m - t`. -/
theorem Lemma29.card_filter (L m t f : ℕ) (hmL : m ≤ L) (hf : f ≤ m - t) :
    ((ThreeSumApsp.boxes L m t).filter fun π => (Cube.starLevels π).card + (Cube.P0Levels π).card = f).card
      = (f + 1) * beta L m (m - f) := by
  -- The pairs of a leaf with `f` symbols `P₀` and a number `e ≤ f`.
  have hpairs : ((univ.filter fun τ : Leaf L => (P0Levels τ).card = f) ×ˢ range (f + 1)).card
      = (f + 1) * beta L m (m - f) := by
    rw [card_product, card_leaves_P0 hmL (by omega), card_range, mul_comm]
  have hpair : ∀ p ∈ (univ.filter fun τ : Leaf L => (P0Levels τ).card = f) ×ˢ range (f + 1),
      (P0Levels p.1).card = f ∧ p.2 < f + 1 := fun p hp =>
    ⟨(mem_filter.1 (mem_product.1 hp).1).2, mem_range.1 (mem_product.1 hp).2⟩
  -- A box goes to "the leaf we get by replacing its stars with P₀" and the number of its stars;
  -- a pair goes to the cube obtained "by turning the e lowest symbols P₀ of that leaf into stars".
  rw [← hpairs]
  refine card_bij' (fun π _ => (Cube.starsToP0 π, (Cube.starLevels π).card))
    (fun p _ => starLowest p.2 p.1) (fun π hπ => ?_) (fun p hp => ?_) (fun π hπ => ?_)
    fun p hp => ?_
  · -- the pair of such a box is such a pair
    have hf := (mem_filter.1 hπ).2
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_range,
      card_P0Levels_starsToP0]
    omega
  · -- the cube of such a pair is such a box: its leaf is the leaf of the pair
    obtain ⟨hτ, -⟩ := hpair p hp
    rw [mem_filter, mem_boxes, ← card_P0Levels_starsToP0, starsToP0_starLowest]
    exact ⟨isBox_starLowest m t p.2 p.1 (by omega), hτ⟩
  · -- from a box to its pair and back
    exact (eq_starLowest_starsToP0 π (mem_boxes.1 (mem_filter.1 hπ).1).2).symm
  · -- from a pair `(τ, e)` to its cube and back: the cube has `min e f = e` stars
    obtain ⟨hτ, he⟩ := hpair p hp
    rw [starsToP0_starLowest, starLevels_starLowest, card_lowest, hτ,
      min_eq_left (by omega)]

/-- **Lemma 29**, first sentence.  "There are at most (m+1) ∑_{d=t}^{m} β_d boxes." -/
theorem lemma_29_count (L m t : ℕ) (hL : 10 * m ≤ L) (ht : t ≤ m) :
    (ThreeSumApsp.boxes L m t).card ≤ (m + 1) * ∑ d ∈ Finset.Icc t m, beta L m d := by
  -- Sort the boxes by the number `f ≤ m - t` of their symbols `P₀` or stars.
  have hsort : (ThreeSumApsp.boxes L m t).card = ∑ f ∈ range (m - t + 1),
      ((ThreeSumApsp.boxes L m t).filter
        fun π => (Cube.starLevels π).card + (Cube.P0Levels π).card = f).card := by
    refine card_eq_sum_card_fiberwise fun π hπ => ?_
    have hi := (mem_boxes.1 (mem_coe.1 hπ)).1
    simp only [coe_range, Set.mem_Iio]
    omega
  -- The order `d = m - f` runs from `t` to `m`.
  have hreflect : ∑ f ∈ range (m - t + 1), beta L m (m - f) = ∑ d ∈ Finset.Icc t m, beta L m d := by
    rw [range_eq_Ico, sum_Ico_reflect _ _ (by omega)]
    congr 1
    ext d
    simp only [mem_Ico, mem_Icc]
    omega
  -- "summing over f ≤ m - t gives the upper bound on the number of boxes", since `f + 1 ≤ m + 1`
  rw [hsort, ← hreflect, mul_sum]
  refine sum_le_sum fun f hf => ?_
  have hfm : f < m - t + 1 := mem_range.1 hf
  rw [Lemma29.card_filter L m t f (by omega) (by omega)]
  exact Nat.mul_le_mul_right _ (by omega)

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Sec4.Theorem30
@[expose] public section

open Finset

namespace ThreeSumApsp

/-- `√K N₀ ≤ K N₀`, because `K ≥ 1`. -/
theorem sqrtKN0_le {L m : ℕ} (hmL : m ≤ L) : sqrtKN0 L m ≤ (ThreeSumApsp.K L m : ℝ) * (ThreeSumApsp.N0 L m : ℝ) := by
  have hK : (1 : ℝ) ≤ (ThreeSumApsp.K L m : ℝ) := by exact_mod_cast Nat.choose_pos hmL
  exact mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt (le_self_pow₀ hK two_ne_zero)).trans_eq (Real.sqrt_sq (by positivity)))
    (Nat.cast_nonneg _)

/-- `binom(L, r) ≥ L` for `1 ≤ r ≤ L/2`: up to the middle the binomial coefficients increase. -/
private lemma le_choose_of_le_half (L : ℕ) : ∀ r, 1 ≤ r → r ≤ L / 2 → L ≤ L.choose r := by
  intro r h1
  induction r, h1 using Nat.le_induction with
  | base => intro _; simp
  | succ r hr ih =>
    intro h
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- `K₀ ≥ 3` in the range of Theorem 30, because `K = binom(L, m) ≥ L ≥ 10`. -/
private lemma three_le_K0 (L m : ℕ) (hm : 1 ≤ m) (hL : 10 * m ≤ L) : 3 ≤ ThreeSumApsp.K0 L m := by
  have hK : L ≤ ThreeSumApsp.K L m := le_choose_of_le_half L m hm (by omega)
  exact Nat.le_sqrt.2 (by omega)

/-- The number `b` of row bands, `N/(K₀ N₀)` rounded up, satisfies `b √K N₀ ≤ 2N`. The two bounds of
the paper's proof on the numbers of bands and of tiles rest on this. If `b ≤ 2` it is the hypothesis
`N ≥ √K N₀`. If `b ≥ 3` then `(b - 1) K₀ N₀ < N`, `b ≤ 3(b - 1)/2`, and `√K ≤ K₀ + 1 ≤ 4K₀/3`. -/
theorem Theorem30.numBands_mul_le {L m N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L)
    (hN : sqrtKN0 L m ≤ N) :
    (numBands L m N : ℝ) * sqrtKN0 L m ≤ 2 * (N : ℝ) := by
  have hN0 : (0 : ℝ) < (ThreeSumApsp.N0 L m : ℝ) := by exact_mod_cast ThreeSumApsp.N0_pos L m
  have hK0 : (3 : ℝ) ≤ (ThreeSumApsp.K0 L m : ℝ) := by exact_mod_cast three_le_K0 L m hm hL
  have hsqrt : Real.sqrt (ThreeSumApsp.K L m : ℝ) ≤ (ThreeSumApsp.K0 L m : ℝ) + 1 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt' (ThreeSumApsp.K L m)).le⟩
  have hband : 0 < (ThreeSumApsp.K0 L m : ℝ) * (ThreeSumApsp.N0 L m : ℝ) := by positivity
  -- `b` is `N/(K₀ N₀)` rounded up
  have hceil : (numBands L m N : ℝ) * ((ThreeSumApsp.K0 L m : ℝ) * (ThreeSumApsp.N0 L m : ℝ))
      ≤ (N : ℝ) + (ThreeSumApsp.K0 L m : ℝ) * (ThreeSumApsp.N0 L m : ℝ) := by
    have h : numBands L m N * bandSize L m ≤ N + bandSize L m - 1 := Nat.div_mul_le_self _ _
    have h' : numBands L m N * (ThreeSumApsp.K0 L m * ThreeSumApsp.N0 L m) ≤ N + ThreeSumApsp.K0 L m * ThreeSumApsp.N0 L m := by
      unfold bandSize at h
      omega
    exact_mod_cast h'
  rcases Nat.lt_or_ge (numBands L m N) 3 with hb | hb
  · have hb' : (numBands L m N : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hb
    exact (mul_le_mul_of_nonneg_right hb' (ThreeSumApsp.sqrtKN0_pos (by omega)).le).trans
      (mul_le_mul_of_nonneg_left hN zero_le_two)
  · have hb' : (3 : ℝ) ≤ (numBands L m N : ℝ) := by exact_mod_cast hb
    have hwide : sqrtKN0 L m ≤ 4 / 3 * ((ThreeSumApsp.K0 L m : ℝ) * (ThreeSumApsp.N0 L m : ℝ)) := by
      unfold sqrtKN0
      nlinarith [hsqrt, hK0, hN0]
    -- `b √K N₀ ≤ (4b/3) K₀ N₀ ≤ 2 (b - 1) K₀ N₀ ≤ 2N`
    nlinarith [mul_le_mul_of_nonneg_left hwide (by linarith : (0 : ℝ) ≤ (numBands L m N : ℝ)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ (numBands L m N : ℝ) - 3) hband.le, hceil]

/-- Proof of Theorem 30, "Preprocessing": "K N₀ D ≤ 7^L". This bounds the number of nonzero entries
of the input array of a band, which is why forming it takes `O(L · 7^L)` operations. -/
theorem Theorem30.K_mul_N0_mul_D_le (L m : ℕ) : ThreeSumApsp.K L m * ThreeSumApsp.N0 L m * ThreeSumApsp.D m ≤ 7 ^ L := by
  -- one summand of the binomial expansion of `(4 + 3)^L`
  calc ThreeSumApsp.K L m * ThreeSumApsp.N0 L m * ThreeSumApsp.D m = L.choose m * 4 ^ m * 3 ^ (L - m) := by unfold ThreeSumApsp.K ThreeSumApsp.N0 ThreeSumApsp.D; ring
    _ ≤ 7 ^ L := Nat.choose_mul_pow_mul_pow_le 4 3 L m

/-- Proof of Theorem 30, "Preprocessing": "the at most 4N²/M tiles, where M = K N₀² is the number of
output entries of a tile". There are `(numBands L m N)²` tiles. Here `N` is the given size, and the
bound comes from `Theorem30.numBands_mul_le`. -/
theorem Theorem30.tiles {L m N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) (hN : sqrtKN0 L m ≤ N) :
    ((numBands L m N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) ^ 2 / (ThreeSumApsp.M L m : ℝ) := by
  have hpos := ThreeSumApsp.sqrtKN0_pos (L := L) (m := m) (by omega)
  rw [← sqrtKN0_sq, le_div_iff₀ (pow_pos hpos 2)]
  calc (numBands L m N : ℝ) ^ 2 * sqrtKN0 L m ^ 2
      = ((numBands L m N : ℝ) * sqrtKN0 L m) ^ 2 := (mul_pow _ _ 2).symm
    _ ≤ (2 * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (Theorem30.numBands_mul_le hm hL hN) 2
    _ = 4 * (N : ℝ) ^ 2 := by ring

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Spec.Sec4.Theorem30.Cubes
@[expose] public section

namespace ThreeSumApsp.Spec

section

variable {L : ℕ} (π : Cube L) (τ : Leaf L) (η : OutStr L)

theorem length_digitsT : (digitsT τ).length = L := length_digitsStr _ τ

theorem digitsT_lt : ∀ d ∈ digitsT τ, d < 10 := digitsStr_lt _ τ

theorem getD_digitsT (ℓ : Fin L) : (digitsT τ).getD ℓ 0 = termIdx (τ ℓ) := getD_digitsStr _ τ ℓ

/-- A list with L members and the right digit at every level is the list of digits of the cube. -/
theorem digitsC_eq_of_getD {l : List ℕ} (hl : l.length = L)
    (h : ∀ ℓ : Fin L, l.getD ℓ 0 = cubeIdx (π ℓ)) : digitsC π = l :=
  digitsStr_eq_of_getD cubeEquiv π hl h

end

theorem digitsC_injective (L : ℕ) : Function.Injective (digitsC : Cube L → List ℕ) :=
  digitsStr_injective _

/-- Every list of L digits below 10 is the list of digits of a leaf. -/
theorem exists_digitsT {L : ℕ} (l : List ℕ) (hl : l.length = L) (hd : ∀ d ∈ l, d < 10) :
    ∃ τ : Leaf L, digitsT τ = l := exists_digitsStr _ l hl hd

private theorem cubeIdx_star : (cubeIdx .star : ℕ) = 10 := rfl

theorem cubeIdx_term (lam : Term) : (cubeIdx (.term lam) : ℕ) = termIdx lam := rfl

/-- P₀ is the only term with the digit 9. -/
theorem termIdx_eq_nine (lam : Term) : (termIdx lam : ℕ) = 9 ↔ lam = .P0 := by
  cases lam with
  | P i j =>
    simp only [termIdx, reduceCtorEq, iff_false]
    omega
  | P0 => simp [termIdx]

section

variable {L : ℕ} (π : Cube L) (τ : Leaf L) (η : OutStr L)

/-- The number of symbols P₀ is the number of digits 9. -/
theorem card_P0Levels : (P0Levels τ).card = (digitsT τ).count 9 := by
  rw [digitsT, digitsStr, List.count_ofFn]
  exact congrArg Finset.card (Finset.filter_congr fun ℓ _ => (termIdx_eq_nine (τ ℓ)).symm)

end

theorem length_starFirst (e : ℕ) (l : List ℕ) : (ThreeSumApsp.Spec.starFirst e l).length = l.length := by
  fun_induction ThreeSumApsp.Spec.starFirst e l <;> simp_all

/-- The digits of `starFirst e l`: a digit 9 with fewer than e digits 9 before it becomes 10. -/
theorem getD_starFirst (e : ℕ) (l : List ℕ) (i : ℕ) :
    (ThreeSumApsp.Spec.starFirst e l).getD i 0
      = if l.getD i 0 = 9 ∧ (l.take i).count 9 < e then 10 else l.getD i 0 := by
  fun_induction ThreeSumApsp.Spec.starFirst e l generalizing i <;> cases i <;> simp_all

/-- Replacing the e lowest symbols P₀ of a leaf by stars is `starFirst e` on its digits. -/
theorem digitsC_starLowest {L : ℕ} (e : ℕ) (τ : Leaf L) :
    digitsC (starLowest e τ) = ThreeSumApsp.Spec.starFirst e (digitsT τ) := by
  refine digitsC_eq_of_getD _ (by rw [length_starFirst, length_digitsT]) fun ℓ => ?_
  have hcount : ((digitsT τ).take ℓ).count 9 = ((P0Levels τ).filter fun ℓ' => ℓ' < ℓ).card := by
    rw [digitsT, digitsStr, List.count_take_ofFn]
    refine congrArg Finset.card (Finset.ext fun ℓ' => ?_)
    rw [Finset.mem_filter_univ, Finset.mem_filter, P0Levels, Finset.mem_filter_univ, Fin.lt_def,
      and_comm]
    exact and_congr_left' (termIdx_eq_nine (τ ℓ'))
  have hmem : ℓ ∈ lowest e (P0Levels τ) ↔
      (digitsT τ).getD ℓ 0 = 9 ∧ ((digitsT τ).take ℓ).count 9 < e := by
    rw [hcount, getD_digitsT, termIdx_eq_nine, lowest, Finset.mem_filter, P0Levels,
      Finset.mem_filter_univ]
  rw [getD_starFirst, starLowest, Cube.starAt]
  by_cases hc : ℓ ∈ lowest e (P0Levels τ)
  · rw [if_pos hc, if_pos (hmem.mp hc), cubeIdx_star]
  · rw [if_neg hc, if_neg fun h => hc (hmem.mpr h), getD_digitsT, cubeIdx_term]

/-- A list without the digit 10 is not changed. -/
theorem starsToNines_of_notMem {s : List ℕ} (h : 10 ∉ s) : starsToNines s = s := by
  rw [starsToNines]
  conv_rhs => rw [← List.map_id s]
  exact List.map_congr_left fun d hd => if_neg fun h' : d = 10 => h (h' ▸ hd)

/-- Turning the stars back into nines undoes `starFirst`. -/
theorem starsToNines_starFirst (e : ℕ) {l : List ℕ} (h : 10 ∉ l) :
    starsToNines (ThreeSumApsp.Spec.starFirst e l) = l := by
  fun_induction ThreeSumApsp.Spec.starFirst e l with
  | case1 l => exact starsToNines_of_notMem h
  | case2 => rfl
  | case3 e l ih => simp_all [starsToNines]
  | case4 e d l hd ih =>
    rw [starsToNines, List.map_cons, if_neg fun h10 : d = 10 => h (h10 ▸ List.mem_cons_self)]
    exact congrArg (d :: ·) (ih fun h' => h (List.mem_cons_of_mem _ h'))

end ThreeSumApsp.Spec
end
end

section
-- Source module: ThreeSumApsp.Spec.Sec4.Theorem30.NineStrings
@[expose] public section

namespace ThreeSumApsp.Spec

/-- The digit of the star does not occur. -/
theorem ten_notMem_of_mem_nineStrs {n lo hi : ℕ} {l : List ℕ} (hl : l ∈ nineStrs n lo hi) :
    10 ∉ l :=
  fun h => absurd (((mem_nineStrs l).1 hl).2.1 10 h) (lt_irrefl 10)

/-- There is no string with more nines than digits, or if the bounds contradict each other. -/
private theorem nineStrs_eq_nil {n lo hi : ℕ} (h : n < lo ∨ hi < lo) : nineStrs n lo hi = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro l hl
  obtain ⟨hlen, -, hlo, hhi⟩ := (mem_nineStrs l).1 hl
  have hcount := List.count_le_length (a := 9) (l := l)
  omega

theorem nineStrs_nodup (n lo hi : ℕ) : (nineStrs n lo hi).Nodup :=
  (pairwise_lt_nineStrs n lo hi).imp fun h => ne_of_lt h

/-- The least string begins with 0 if not all digits have to be nines. -/
private theorem nineFirst_succ {n lo : ℕ} (h : lo ≤ n) :
    ThreeSumApsp.Spec.nineFirst (n + 1) lo = 0 :: ThreeSumApsp.Spec.nineFirst n lo := by
  rw [ThreeSumApsp.Spec.nineFirst, ThreeSumApsp.Spec.nineFirst, Nat.succ_sub h, List.replicate_succ, List.cons_append]

/-- The string of nines. -/
private theorem nineFirst_self_succ (n : ℕ) : ThreeSumApsp.Spec.nineFirst (n + 1) (n + 1) = 9 :: ThreeSumApsp.Spec.nineFirst n n := by
  simp [ThreeSumApsp.Spec.nineFirst, List.replicate_succ]

/-- Without strings of n digits there are no strings of n + 1 digits that begin below 9. -/
private theorem flatMap_map_nil (l : List ℕ) :
    l.flatMap (fun d => ([] : List (List ℕ)).map (d :: ·)) = [] :=
  List.flatMap_eq_nil_iff.2 fun _ _ => rfl

theorem head?_nineStrs {n lo hi : ℕ} (h : lo ≤ n) (h' : lo ≤ hi) :
    (nineStrs n lo hi).head? = some (ThreeSumApsp.Spec.nineFirst n lo) := by
  induction n generalizing lo hi with
  | zero =>
    obtain rfl : lo = 0 := by omega
    rfl
  | succ n ih =>
    rw [nineStrs]
    rcases Nat.lt_or_ge n lo with hlo | hlo
    · -- all digits are nines
      obtain rfl : lo = n + 1 := by omega
      rw [nineStrs_eq_nil (Or.inl (Nat.lt_succ_self n)), if_neg (by omega), flatMap_map_nil,
        List.nil_append, List.head?_map, Nat.add_sub_cancel, ih le_rfl (by omega),
        nineFirst_self_succ]
      rfl
    · rw [List.range_succ_eq_map, List.flatMap_cons, List.append_assoc, List.head?_append,
        List.head?_map, ih hlo h', nineFirst_succ hlo]
      rfl

section

variable {n lo hi : ℕ}

end

section

variable {n lo hi i : ℕ}

end

end ThreeSumApsp.Spec
end
end

section
-- Source module: ThreeSumApsp.Spec.Sec4.Theorem30.QueryLists
@[expose] public section

namespace ThreeSumApsp.Spec

section

variable {L m t : ℕ} {η : OutStr L}

/-- There are ∑_{d < t} α_d such leaves. -/
theorem length_lowList (ht : t ≤ m) (w : List ℕ) :
    (lowList m t w).length = ∑ d ∈ Finset.range t, alpha m d := by
  rw [lowList, List.length_map, length_nineStrs]
  -- a string with f nines gives a leaf of order d = m - f: reflect the sum
  refine Finset.sum_nbij' (fun f => m - f) (fun d => m - d) ?_ ?_ ?_ ?_
    fun f hf => by rw [alpha, Nat.choose_symm (Finset.mem_Icc.mp hf).2]
  all_goals
    simp only [Finset.mem_Icc, Finset.mem_range]
    intro a ha
    omega

/-- "This means that w has exactly α_t boxes." -/
theorem length_boxesOf (ht : t ≤ m) (w : List ℕ) : (boxesOf m t w).length = alpha m t := by
  rw [boxesOf, List.length_map, length_nineStrs, Finset.Icc_self, Finset.sum_singleton, alpha,
    Nat.choose_symm ht, Nat.sub_sub_self ht]

end

end ThreeSumApsp.Spec
end
end

section
-- Source module: ThreeSumApsp.Spec.Sec4.Theorem30.StarBoxes
@[expose] public section

namespace ThreeSumApsp.Spec

/-- A member of the list comes from a leaf with between e and m - t symbols P₀. -/
private theorem exists_leaf_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ}
    (h : l ∈ starBoxes L m t e) :
    ∃ τ : Leaf L, e ≤ (P0Levels τ).card ∧ (P0Levels τ).card ≤ m - t ∧
      digitsC (starLowest e τ) = l := by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h
  obtain ⟨hlen, hdig, hlo, hhi⟩ := (mem_nineStrs l').1 hl'
  obtain ⟨τ, rfl⟩ := exists_digitsT (L := L) l' hlen hdig
  exact ⟨τ, by rwa [card_P0Levels], by rwa [card_P0Levels], digitsC_starLowest e τ⟩

/-- The list contains exactly the boxes with e stars. -/
theorem mem_starBoxes {L : ℕ} (m t e : ℕ) (π : Cube L) :
    digitsC π ∈ starBoxes L m t e ↔ π ∈ boxesWithStars L m t e := by
  rw [mem_boxesWithStars]
  constructor
  · intro h
    obtain ⟨τ, hlo, hhi, hτ⟩ := exists_leaf_of_mem_starBoxes h
    obtain rfl : π = starLowest e τ := digitsC_injective L hτ.symm
    refine ⟨isBox_starLowest m t e τ hhi, ?_⟩
    rw [starLevels_starLowest, card_lowest]
    omega
  · rintro ⟨hbox, he⟩
    have hπ := eq_starLowest_starsToP0 π hbox.2
    have hcard := card_P0Levels_starsToP0 π
    rw [he] at hπ
    refine List.mem_map.2 ⟨digitsT (Cube.starsToP0 π),
      (mem_nineStrs _).2 ⟨length_digitsT _, digitsT_lt _, ?_, ?_⟩, ?_⟩
    · rw [← card_P0Levels]
      omega
    · rw [← card_P0Levels, hcard]
      exact hbox.1
    · rw [← digitsC_starLowest, ← hπ]

/-- Every member of the list is a cube. -/
theorem exists_of_mem_starBoxes {L m t e : ℕ} (l : List ℕ) (h : l ∈ starBoxes L m t e) :
    ∃ π : Cube L, digitsC π = l := by
  obtain ⟨τ, -, -, hτ⟩ := exists_leaf_of_mem_starBoxes h
  exact ⟨_, hτ⟩

/-- No box occurs twice in the list: turning the stars back into nines gives the leaf. -/
theorem starBoxes_nodup (L m t e : ℕ) : (starBoxes L m t e).Nodup := by
  refine (nineStrs_nodup _ _ _).map_on fun x hx y hy h => ?_
  rw [← starsToNines_starFirst e (ten_notMem_of_mem_nineStrs hx), h,
    starsToNines_starFirst e (ten_notMem_of_mem_nineStrs hy)]

/-- The list has as many members as there are boxes with e stars. -/
theorem length_starBoxes (L m t e : ℕ) :
    (starBoxes L m t e).length = (boxesWithStars L m t e).card := by
  classical
  have himage : (boxesWithStars L m t e).image digitsC = (starBoxes L m t e).toFinset := by
    ext l
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact (mem_starBoxes m t e π).2 hπ
    · intro hl
      obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes l hl
      exact ⟨π, (mem_starBoxes m t e π).1 hl, rfl⟩
  rw [← List.toFinset_card_of_nodup (starBoxes_nodup L m t e), ← himage,
    Finset.card_image_of_injective _ (digitsC_injective L)]

/-- All lists together have as many members as there are boxes (Lemma 29). -/
theorem sum_length_starBoxes (L m t : ℕ) :
    ((List.range (m - t + 1)).map fun e => (starBoxes L m t e).length).sum
      = (ThreeSumApsp.boxes L m t).card := by
  have hfibres : (ThreeSumApsp.boxes L m t).card = ∑ e ∈ Finset.range (m - t + 1),
      ((ThreeSumApsp.boxes L m t).filter fun π => (Cube.starLevels π).card = e).card := by
    refine Finset.card_eq_sum_card_fiberwise fun π hπ => ?_
    have := (mem_boxes.1 (Finset.mem_coe.1 hπ)).1
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  rw [List.sum_map_range, hfibres]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [length_starBoxes]
  refine congrArg Finset.card (Finset.ext fun π => ?_)
  rw [mem_boxesWithStars, Finset.mem_filter, mem_boxes]

end ThreeSumApsp.Spec
end
end

section
-- Source module: ThreeSumApsp.Programs.Sec2.PrunedEnc.Contracts
@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

section Entries

variable (lim : Limits) (P : Program) (c : ℕ)

end Entries

/-- `9^L ≤ retW L r`. -/
theorem nine_pow_le_retW (L r : ℕ) : 9 ^ L ≤ retW L r := by
  induction L generalizing r with
  | zero => simp [retW]
  | succ L ih =>
    cases r with
    | zero => simp only [retW, pow_succ]; have := ih 0; omega
    | succ r => simp only [retW, pow_succ]; have := ih (r + 1); omega

end Light.Sec2
end
end

section
-- Source module: ThreeSumApsp.Programs.Sec4.ChoosingParameters.Setup
@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace Query31

end Query31

theorem le_D_logFour (D₀ : ℕ) : D₀ ≤ ThreeSumApsp.D (logFour D₀) := Nat.le_pow_clog (by norm_num) D₀

/-- The ceiling ⌈log₄ D⌉ in natural numbers. -/
theorem ceil_logb_four (D₀ : ℕ) : ⌈Real.logb 4 (D₀ : ℝ)⌉₊ = logFour D₀ := by
  have := Real.natCeil_logb_natCast 4 D₀
  simpa [logFour] using this

/-- m ≥ 1 means D ≥ 2. -/
theorem two_le_of_clog {D₀ : ℕ} (h : 1 ≤ logFour D₀) : 2 ≤ D₀ := by
  by_contra hc
  have : logFour D₀ = 0 := Nat.clog_of_right_le_one (by omega) 4
  omega

end Light.Sec4
end
end

section
-- Source module: ThreeSumApsp.Programs.Sec4.Theorem30.Time
@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

theorem Hyp30.m_le {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : p.m ≤ p.L := by
  have := h.L_ge
  omega

theorem Hyp30.L_pos {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : 1 ≤ p.L := by
  have := h.L_ge
  have := h.m_pos
  omega

namespace Within8

variable {f g : Sec2.Par → ℕ → ℕ}

end Within8

/-- For every e ≤ m - t with e ≤ L there is a box with e stars. -/
theorem one_le_length_starBoxes {L m t e : ℕ} (he : e ≤ m - t) (hL : e ≤ L) :
    1 ≤ (starBoxes L m t e).length := by
  have hhead := head?_nineStrs (n := L) (lo := e) (hi := m - t) hL he
  rw [starBoxes, List.length_map]
  cases hl : nineStrs L e (m - t) with
  | nil => rw [hl] at hhead; simp at hhead
  | cons a l => simp

/-- There are at least m - t + 1 boxes: one for each number of stars. -/
theorem succ_le_card_boxes {L m t : ℕ} (hL : m ≤ L) : m - t + 1 ≤ (boxes L m t).card := by
  have hsum := List.length_le_sum_of_one_le
    ((List.range (m - t + 1)).map fun e => (starBoxes L m t e).length) fun n hn => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
      have := List.mem_range.1 he
      exact one_le_length_starBoxes (by omega) (by omega)
  rwa [sum_length_starBoxes, List.length_map, List.length_range] at hsum

/-- The time for a tile, in closed form. -/
theorem tTile_eq (L m t : ℕ) : tTile L m t
    = tNewRoot + (m - t + 1) * (tNineFirst L + 120) + (boxes L m t).card * tFillStep L + 60 := by
  have hrounds : ∀ k, ((List.range k).map fun e => tFillList L (starBoxes L m t e).length + 60).sum
      = k * (tNineFirst L + 120)
        + ((List.range k).map fun e => (starBoxes L m t e).length).sum * tFillStep L := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tFillList]
      ring
  rw [tTile, hrounds, sum_length_starBoxes]
  ring

/-- The query cost of Theorem 30 is at least L. -/
theorem cast_L_le_costQuery (L m t : ℕ) : (L : ℝ) ≤ costQuery L m t := by
  have hsum : (1 : ℝ) ≤ ∑ d ∈ range (t + 1), (alpha m d : ℝ) := by
    rw [show (1 : ℝ) = (alpha m 0 : ℝ) by simp [alpha]]
    exact single_le_sum (f := fun d => (alpha m d : ℝ)) (fun _ _ => by positivity) (by simp)
  exact le_mul_of_one_le_right (Nat.cast_nonneg L) hsum

/-- **A query**, once the digits of its output string are known, takes O(L) steps for each number
that it reads. -/
theorem exists_tQueryCore_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ L m t : ℕ, 1 ≤ L → m ≤ L → t ≤ m →
    (tQueryCore L m t : ℝ) ≤ C * costQuery L m t := by
  refine ⟨900, by norm_num, fun L m t hL1 hmL ht => ?_⟩
  have hnat : tQueryCore L m t ≤ 900 * (L * ∑ d ∈ range (t + 1), alpha m d) := by
    have hpos : 1 ≤ alpha m t := Nat.mul_pos (Nat.choose_pos ht) (by positivity)
    rw [tQueryCore, length_lowList ht [], length_boxesOf ht [], sum_range_succ]
    simp only [tScatter, tHorner, tLookup, tNineNext, tNineFirst]
    generalize ∑ d ∈ range t, alpha m d = low
    generalize alpha m t = a at *
    have hlow : low * (60 * L + 30 + (20 * L + 10) + (90 * m + 60) + 90) ≤ low * (360 * L) :=
      Nat.mul_le_mul_left _ (by omega)
    have hboxes : a * (60 * L + 30 + (20 * L + 12) + (90 * m + 60) + 90) ≤ a * (362 * L) :=
      Nat.mul_le_mul_left _ (by omega)
    have hL : L ≤ a * L := Nat.le_mul_of_pos_left _ hpos
    rw [show 900 * (L * (low + a))
      = low * (360 * L) + a * (362 * L) + 540 * (low * L) + 538 * (a * L) by ring]
    omega
  unfold costQuery
  exact_mod_cast hnat

end Light.Sec4
end
end

section
-- Source module: ThreeSumApsp.Programs.Sec4.ChoosingParameters.Parameters
@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-- t ≤ m. -/
theorem RatParams.t_le (G : RatParams) (m : ℕ) : G.t m ≤ m := by
  unfold RatParams.t
  have hq := G.hq
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have h1 : 10 * G.p * m ≤ 9 * G.q * m := Nat.mul_le_mul_right _ G.hθ.le
  have h2 : G.p * m ≤ G.q * m := by
    have e1 : 10 * G.p * m = 10 * (G.p * m) := by ring
    have e2 : 9 * G.q * m = 9 * (G.q * m) := by ring
    omega
  omega

/-- a m ≤ b L. -/
theorem RatParams.am_le (G : RatParams) (m : ℕ) : G.a * m ≤ G.b * G.L m := by
  unfold RatParams.L
  have hb := G.hb
  have hdiv := Nat.div_add_mod (G.a * m + G.b - 1) G.b
  have hmod := Nat.mod_lt (G.a * m + G.b - 1) (by omega : 0 < G.b)
  omega

/-- p m ≤ q m. -/
theorem RatParams.pm_le (G : RatParams) (m : ℕ) : G.p * m ≤ G.q * m :=
  Nat.mul_le_mul_right _ (by have := G.hθ; omega)

namespace Pre31

end Pre31

end Light.Sec4
end
end

section
-- Source module: ThreeSumApsp.Programs.Sec4.Theorem30.TimeOfBlock
@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

/-- `(L + 1) 4^L ≤ 9^L`. -/
theorem succ_mul_four_pow_le_nine_pow (L : ℕ) : (L + 1) * 4 ^ L ≤ 9 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    calc (L + 1 + 1) * 4 ^ (L + 1) = 4 * ((L + 2) * 4 ^ L) := by ring
      _ ≤ 4 * ((2 * (L + 1)) * 4 ^ L) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 8 * ((L + 1) * 4 ^ L) := by ring
      _ ≤ 9 * 9 ^ L := Nat.mul_le_mul (by norm_num) ih
      _ = 9 ^ (L + 1) := by ring

/-- The time of the shared stage with pruned encodings, without `10^L`: a part of order
`retW L m` (the number of leaves with at most m nines, at least `9^L`), a part of order `N L`, and a
part for each band. -/
theorem sharedShapeP_le_ret (p : Sec2.Par) (hmL : p.m ≤ p.L) : Sec2.sharedShapeP p
    ≤ 7 * (Sec2.retW p.L p.m + (p.N + 1) * (p.L + 1)
      + p.nB * (Sec2.retW p.L p.m + p.L * 7 ^ p.L)) := by
  have hR := Sec2.nine_pow_le_retW p.L p.m
  have hQ := succ_mul_four_pow_le_nine_pow p.L
  have hK : p.K ≤ 4 ^ p.L :=
    (Nat.choose_le_two_pow p.L p.m).trans (Nat.pow_le_pow_left (by norm_num) _)
  have hD : p.D ≤ 4 ^ p.L := by
    change 4 ^ p.m ≤ 4 ^ p.L
    exact Nat.pow_le_pow_right (by norm_num) hmL
  have hL4 : p.L + 1 ≤ 4 ^ p.L :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by norm_num) _)
  have hKK : p.KK ≤ p.K := Nat.sqrt_le _
  have hKND : p.K * p.N0 * p.D ≤ p.S7 := Theorem30.K_mul_N0_mul_D_le p.L p.m
  have hS7 : p.S7 ≤ 9 ^ p.L := Nat.pow_le_pow_left (by norm_num) _
  have hsqrt : Nat.sqrt p.K ≤ p.K := Nat.sqrt_le_self _
  have hLo : p.Lo ≤ p.L := Nat.sub_le _ _
  have hentries : p.KK * p.N0 * p.D ≤ p.S7 :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKK)) hKND
  unfold Sec2.sharedShapeP Sec2.bandArrayShape
  change _ ≤ 7 * (Sec2.retW p.L p.m + (p.N + 1) * (p.L + 1)
    + p.nB * (Sec2.retW p.L p.m + p.L * p.S7))
  generalize Sec2.retW p.L p.m = R at *
  generalize 4 ^ p.L = F at *
  generalize 9 ^ p.L = G at *
  generalize p.S7 = S7 at *
  generalize p.K = K at *
  generalize p.KK * p.N0 * p.D = E at *
  generalize p.KK = KK at *
  generalize p.D = D at *
  generalize p.nB = nB at *
  generalize p.Lo = Lo at *
  generalize p.N = N at *
  generalize p.L = L at *
  generalize p.m = m at *
  have hFQ : F ≤ (L + 1) * F := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
  -- the summands, one after the other
  have hsq : (L + 1) ^ 2 ≤ (L + 1) * F := by
    rw [sq]
    exact Nat.mul_le_mul_left _ hL4
  have htable : (KK + 1) * (L + 1) ≤ (L + 1) * F + L + 1 :=
    (Nat.mul_le_mul_right _ (by omega : KK + 1 ≤ F + 1)).trans (le_of_eq (by ring))
  have hdig4 : (D + 1) * (m + 1) ≤ (L + 1) * F + L + 1 :=
    (Nat.mul_le_mul (by omega : D + 1 ≤ F + 1) (by omega : m + 1 ≤ L + 1)).trans
      (le_of_eq (by ring))
  have harray : (E + 1) * (L + 1) ≤ L * S7 + S7 + L + 1 :=
    (Nat.mul_le_mul_right _ (by omega) : _ ≤ (S7 + 1) * (L + 1)).trans (le_of_eq (by ring))
  have hdig3 : (N + 1) * (Lo + 1) ≤ (N + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
  have hbands : nB * (R + (S7 + (E + 1) * (L + 1))) ≤ 4 * (nB * (R + L * S7)) :=
    (Nat.mul_le_mul_left _ (by omega : _ ≤ 4 * (R + L * S7))).trans (le_of_eq (by ring))
  omega

/-- **A query** takes `O(L ∑_{d ≤ t} α_d)` steps. -/
theorem exists_tQueryAt_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t : ℕ), Hyp30 p t →
    (tQueryAt p.L p.m t : ℝ) ≤ C * costQuery p.L p.m t := by
  obtain ⟨C, hC, hcore⟩ := exists_tQueryCore_le
  refine ⟨C + 510, by positivity, fun p t h => ?_⟩
  have hcore := hcore p.L p.m t h.L_pos h.m_le h.t_le
  have hL := cast_L_le_costQuery p.L p.m t
  have hL1 : (1 : ℝ) ≤ p.L := by exact_mod_cast h.L_pos
  -- tQueryAt = 70 L + 440 + tQueryCore
  unfold tQueryAt tOutDigits
  push_cast
  linarith

end Light.Sec4
end
end

section
-- Source module: ThreeSumApsp.Programs.Sec4.ChoosingParameters.Costs
@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

section
variable (G : RatParams)

/-- A quantity that is bounded below the threshold, and at most a constant times a cost from the
threshold on, is at most a constant times every bound t ≥ 1 that dominates the cost. -/
theorem exists_le_of_small_of_large {C : ℝ} (hC : 0 ≤ C) {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (D₀ : ℕ) (cost t z : ℝ), 1 ≤ t → (G.m₀ ≤ logFour D₀ → cost ≤ C * t) →
      (logFour D₀ < G.m₀ → z ≤ S) → (G.m₀ ≤ logFour D₀ → z ≤ K * cost + S) → z ≤ A * t := by
  refine ⟨S + K * C, by positivity, fun D₀ cost t z ht hcost hsmall hlarge => ?_⟩
  have hsplit : (S + K * C) * t = S * t + K * (C * t) := by ring
  have hSt : S ≤ S * t := le_mul_of_one_le_right hS ht
  rw [hsplit]
  by_cases hm : logFour D₀ < G.m₀
  · linarith [hsmall hm, mul_nonneg hK (mul_nonneg hC (by linarith : (0 : ℝ) ≤ t))]
  · linarith [hlarge (by omega), mul_le_mul_of_nonneg_left (hcost (by omega)) hK]

/-- Setting up takes O(L + N 4^m) steps. -/
theorem exists_tPre31_le_setup : ∃ k : ℕ, ∀ c0 N D₀ : ℕ, G.m₀ ≤ logFour D₀ →
    tPre31P c0 G N D₀ ≤ k * (G.L (logFour D₀) + 1 + N * 4 ^ logFour D₀ + N)
      + tPreCoreP c0 (parOf G N D₀) (switchOf31 G D₀) := by
  refine ⟨20 + 20 * G.b + 20 * G.q + 352, fun c0 N D₀ hm => ?_⟩
  have ham := G.am_le (logFour D₀)
  have hpm := G.pm_le (logFour D₀)
  have hmL : logFour D₀ ≤ G.L (logFour D₀) := by have := G.ten_le_L (logFour D₀); omega
  have hDF : D₀ ≤ 4 ^ logFour D₀ := le_D_logFour D₀
  unfold tPre31P
  rw [if_neg (not_lt.2 hm)]
  simp only [tLog4, tCeilMul, tPadX, tCopy, tFill, ThreeSumApsp.D]
  generalize tPreCoreP c0 (parOf G N D₀) (switchOf31 G D₀) = tp
  generalize G.L (logFour D₀) = L at *
  generalize logFour D₀ = m at *
  generalize 4 ^ m = F at *
  have hcopy : D₀ * N ≤ N * F := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hDF
  have hfill : (F - D₀) * N ≤ N * F := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hqL : G.q * m ≤ G.q * L := Nat.mul_le_mul_left _ hmL
  have hpad : N * (16 * F + 80) = 16 * (N * F) + 80 * N := by ring
  have hk : (20 + 20 * G.b + 20 * G.q + 352) * (L + 1 + N * F + N)
      = 20 * L + 20 * (G.b * L) + 20 * (G.q * L) + (20 + 20 * G.b + 20 * G.q) * (1 + N * F + N)
        + 352 * (L + 1 + N * F + N) := by ring
  have := Nat.zero_le ((20 + 20 * G.b + 20 * G.q) * (1 + N * F + N))
  omega

end

end Light.Sec4
end
end

section
-- Source module: ThreeSumApsp.Sec4.Table2.LogBounds
@[expose] public section

namespace ThreeSumApsp

private lemma log_three_mem : Real.log 3 ∈ Set.Icc logThreeLo logThreeHi :=
  ⟨le_trans (by (norm_num [ThreeSumApsp.logApprox, ThreeSumApsp.logErr, ThreeSumApsp.seriesArg,
                   ThreeSumApsp.logTwoLo, ThreeSumApsp.logTwoHi, ThreeSumApsp.logThreeLo, ThreeSumApsp.logThreeHi,
                   ThreeSumApsp.logTenLo, ThreeSumApsp.logTenHi, Finset.sum_range_succ, ThreeSumApsp.rhoC])) (log_mem_b299791 2 7).1, (log_mem_b299791 2 7).2.trans (by (norm_num [ThreeSumApsp.logApprox, ThreeSumApsp.logErr, ThreeSumApsp.seriesArg,
                                                                                                                                                                           ThreeSumApsp.logTwoLo, ThreeSumApsp.logTwoHi, ThreeSumApsp.logThreeLo, ThreeSumApsp.logThreeHi,
                                                                                                                                                                           ThreeSumApsp.logTenLo, ThreeSumApsp.logTenHi, Finset.sum_range_succ, ThreeSumApsp.rhoC]))⟩

/-- `q(θ)` written out in terms of `log 2` and `log 3`. -/
private lemma qOf_eq_div (θ : ℝ) :
    qOf θ = (-θ * Real.log θ - (1 - θ) * Real.log (1 - θ) + θ * (2 * Real.log 3))
      / (2 * Real.log 2) := by
  unfold qOf entropy
  rw [Real.log_four, Real.log_nine]

/-- An upper bound on `q(θ)` at a rational `θ`. The hypothesis `h` is `H(θ) + θ ln 9 ≤ r ln 4` with
every logarithm replaced by the bound that makes the inequality harder. Here `2^k` is the power of
two nearest to `θ`; four terms of the series for `log θ` and for `log (1 - θ)` are enough for every
entry of Table 2. -/
theorem qOf_le (k : ℤ) {θ r : ℝ} (h0 : 0 < θ := by (norm_num [ThreeSumApsp.logApprox, ThreeSumApsp.logErr, ThreeSumApsp.seriesArg,
                                                      ThreeSumApsp.logTwoLo, ThreeSumApsp.logTwoHi, ThreeSumApsp.logThreeLo, ThreeSumApsp.logThreeHi,
                                                      ThreeSumApsp.logTenLo, ThreeSumApsp.logTenHi, Finset.sum_range_succ, ThreeSumApsp.rhoC])) (h1 : θ < 1 := by (norm_num [ThreeSumApsp.logApprox, ThreeSumApsp.logErr, ThreeSumApsp.seriesArg,
                                                                                                                                                                     ThreeSumApsp.logTwoLo, ThreeSumApsp.logTwoHi, ThreeSumApsp.logThreeLo, ThreeSumApsp.logThreeHi,
                                                                                                                                                                     ThreeSumApsp.logTenLo, ThreeSumApsp.logTenHi, Finset.sum_range_succ, ThreeSumApsp.rhoC]))
    (hr : 0 ≤ r := by (norm_num [ThreeSumApsp.logApprox, ThreeSumApsp.logErr, ThreeSumApsp.seriesArg,
                         ThreeSumApsp.logTwoLo, ThreeSumApsp.logTwoHi, ThreeSumApsp.logThreeLo, ThreeSumApsp.logThreeHi,
                         ThreeSumApsp.logTenLo, ThreeSumApsp.logTenHi, Finset.sum_range_succ, ThreeSumApsp.rhoC]))
    (h : -θ * (logApprox k 4 θ - logErr k 4 θ)
        - (1 - θ) * (logApprox 0 4 (1 - θ) - logErr 0 4 (1 - θ)) + θ * (2 * logThreeHi)
      ≤ r * (2 * logTwoLo) := by (norm_num [ThreeSumApsp.logApprox, ThreeSumApsp.logErr, ThreeSumApsp.seriesArg,
                                    ThreeSumApsp.logTwoLo, ThreeSumApsp.logTwoHi, ThreeSumApsp.logThreeLo, ThreeSumApsp.logThreeHi,
                                    ThreeSumApsp.logTenLo, ThreeSumApsp.logTenHi, Finset.sum_range_succ, ThreeSumApsp.rhoC])) : qOf θ ≤ r := by
  have hcompl : 0 < 1 - θ := sub_pos.2 h1
  rw [qOf_eq_div, div_le_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two))]
  have hlog := mul_le_mul_of_nonneg_left (log_mem_b299791 k 4 h0).1 h0.le
  have hlogc := mul_le_mul_of_nonneg_left (log_mem_b299791 0 4 hcompl).1 hcompl.le
  have hthree := mul_le_mul_of_nonneg_left log_three_mem.2 h0.le
  have htwo := mul_le_mul_of_nonneg_left log_two_mem.1 hr
  linarith [h, hlog, hlogc, hthree, htwo]

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Sec4.Corollary31.RationalParameters
@[expose] public section

namespace ThreeSumApsp

/-- `L = ⌈c m⌉` for a rational `c = a/b`. -/
theorem levelsOf_div (a m : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    levelsOf ((a : ℝ) / b) m = (a * m + b - 1) / b := by
  unfold levelsOf
  rw [← Nat.ceilDiv_eq_add_pred_div, ← Nat.ceil_div_eq_ceilDiv (a * m) hb]
  congr 1
  push_cast
  ring

/-- `t = ⌈θ m⌉` for a rational `θ = p/q`. -/
theorem switchOf_div (p m : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    switchOf ((p : ℝ) / q) m = (p * m + q - 1) / q := by
  unfold switchOf
  rw [← Nat.ceilDiv_eq_add_pred_div, ← Nat.ceil_div_eq_ceilDiv (p * m) hq]
  congr 1
  push_cast
  ring

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Pruned.Within8p
@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

private theorem nine_mul_choose_succ (L j : ℕ) :
    9 * (L.choose (j + 1) * 9 ^ (L - (j + 1))) = L.choose (j + 1) * 9 ^ (L - j) := by
  rcases Nat.lt_or_ge j L with hj | hj
  · obtain ⟨k, rfl⟩ : ∃ k, L = j + 1 + k := ⟨L - (j + 1), by omega⟩
    rw [show j + 1 + k - (j + 1) = k by omega, show j + 1 + k - j = k + 1 by omega, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- `retW L r` counts the strings of `L` digits with at most `r` nines. -/
theorem retW_eq_sum (L r : ℕ) :
    Sec2.retW L r = ∑ j ∈ range (r + 1), L.choose j * 9 ^ (L - j) := by
  induction L generalizing r with
  | zero =>
    rw [Finset.sum_range_succ']
    simp [Sec2.retW]
  | succ L ih =>
    cases r with
    | zero =>
      simp [Sec2.retW, ih, pow_succ]
      ring
    | succ r =>
      rw [Sec2.retW, ih, ih, Finset.sum_range_succ' _ (r + 1),
        Finset.sum_range_succ' (fun j => (L + 1).choose j * 9 ^ (L + 1 - j)) (r + 1)]
      simp only [Nat.choose_succ_succ, Nat.choose_zero_right, add_mul, Finset.sum_add_distrib,
        Nat.add_sub_add_right, Nat.sub_zero]
      rw [Nat.mul_add, Finset.mul_sum, Finset.sum_congr rfl fun j _ => nine_mul_choose_succ L j]
      simp only [Nat.succ_eq_add_one]
      ring

/-- `retW L m = ∑_{d ≤ m} β_d`. -/
theorem retW_eq_retained {L m : ℕ} (hmL : m ≤ L) : Sec2.retW L m = retained L m := by
  rw [retW_eq_sum, retained, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := Finset.mem_range.1 hd
  simp only [beta]
  rw [show m + 1 - 1 - d = m - d by omega, show L - (m - d) = L - m + d by omega]

section facts

variable {p : Sec2.Par} {t : ℕ}

theorem Hyp30.sqrtKN0_pos (h : Hyp30 p t) : 0 < sqrtKN0 p.L p.m := ThreeSumApsp.sqrtKN0_pos h.m_le

/-- `√M = √K N₀`. -/
theorem sqrt_M_eq (L m : ℕ) (hmL : m ≤ L) :
    Real.sqrt (ThreeSumApsp.M L m : ℝ) = sqrtKN0 L m := by
  rw [← sqrtKN0_sq, Real.sqrt_sq (ThreeSumApsp.sqrtKN0_pos hmL).le]

/-- `9^L ≤ ∑_{d ≤ m} β_d`. -/
theorem nine_pow_le_retained {L m : ℕ} (hmL : m ≤ L) : 9 ^ L ≤ retained L m :=
  retW_eq_retained hmL ▸ Sec2.nine_pow_le_retW L m

/-- `K N₀ 4^m ≤ ∑_{d ≤ m} β_d`. -/
theorem KND_le_retained {L m : ℕ} (hmL : m ≤ L) :
    K L m * N0 L m * 4 ^ m ≤ retained L m :=
  (Theorem30.K_mul_N0_mul_D_le L m).trans
    ((Nat.pow_le_pow_left (by norm_num) L).trans (nine_pow_le_retained hmL))

/-- `√K N₀ 4^m ≤ ∑_{d ≤ m} β_d`. -/
theorem sqrtKN0_mul_pow_le_retained {L m : ℕ} (hmL : m ≤ L) :
    sqrtKN0 L m * (4 : ℝ) ^ m ≤ (retained L m : ℝ) := by
  calc sqrtKN0 L m * (4 : ℝ) ^ m ≤ (K L m : ℝ) * (N0 L m : ℝ) * (4 : ℝ) ^ m := by
        gcongr
        exact sqrtKN0_le hmL
    _ = ((K L m * N0 L m * 4 ^ m : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (retained L m : ℝ) := by exact_mod_cast KND_le_retained hmL

/-- `√K N₀ ≤ ∑_{d ≤ m} β_d`. -/
theorem sqrtKN0_le_retained {L m : ℕ} (hmL : m ≤ L) : sqrtKN0 L m ≤ (retained L m : ℝ) := by
  have h := sqrtKN0_mul_pow_le_retained hmL
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  nlinarith [(ThreeSumApsp.sqrtKN0_pos hmL).le]

/-- The first term of `cost8p` is not negative. -/
theorem cost8p_first_nonneg (L m t N : ℕ) :
    0 ≤ (L : ℝ) * ((m : ℝ) + 1) * (tailBeta L m t / (ThreeSumApsp.M L m : ℝ)) * (N : ℝ) ^ 2 := by
  have : 0 ≤ tailBeta L m t := sum_nonneg fun _ _ => Nat.cast_nonneg _
  positivity

/-- `cost8p` with `√M` under its name `√K N₀`. -/
theorem cost8p_eq {L m : ℕ} (t N : ℕ) (hmL : m ≤ L) :
    cost8p L m t N = (L : ℝ) * ((m : ℝ) + 1) * (tailBeta L m t / (ThreeSumApsp.M L m : ℝ))
        * (N : ℝ) ^ 2 + (L : ℝ) * (N : ℝ) * (retained L m : ℝ) / sqrtKN0 L m := by
  rw [cost8p, sqrt_M_eq L m hmL]

/-- A quantity whose product with `√K N₀` is at most `k L N R` is at most `k cost8p`. -/
theorem le_cost8p_of_mul (h : Hyp30 p t) {x k : ℝ} (hk : 0 ≤ k)
    (hx : x * sqrtKN0 p.L p.m ≤ k * ((p.L : ℝ) * (p.N : ℝ) * (retained p.L p.m : ℝ))) :
    x ≤ k * cost8p p.L p.m t p.N := by
  have hs := h.sqrtKN0_pos
  have hfirst := cost8p_first_nonneg p.L p.m t p.N
  rw [cost8p_eq t p.N h.m_le]
  have hx' : x ≤ k * ((p.L : ℝ) * (p.N : ℝ) * (retained p.L p.m : ℝ) / sqrtKN0 p.L p.m) := by
    rw [mul_div_assoc', le_div_iff₀ hs]
    exact hx
  nlinarith

theorem Hyp30.one_le_L_real (h : Hyp30 p t) : (1 : ℝ) ≤ (p.L : ℝ) := by
  exact_mod_cast h.L_pos

theorem Hyp30.one_le_retained (h : Hyp30 p t) : (1 : ℝ) ≤ (retained p.L p.m : ℝ) := by
  have := nine_pow_le_retained h.m_le
  have : 1 ≤ retained p.L p.m := le_trans (Nat.one_le_pow _ _ (by norm_num)) this
  exact_mod_cast this

theorem Hyp30.one_le_N (h : Hyp30 p t) : 1 ≤ p.N := by
  have hs := h.sqrtKN0_pos
  have := h.N_ge
  have : (0 : ℝ) < p.N := lt_of_lt_of_le hs this
  exact_mod_cast this

end facts

namespace Within8p

variable {f g : Sec2.Par → ℕ → ℕ}

theorem of_le (hg : Within8p g) (h : ∀ p t, Hyp30 p t → f p t ≤ g p t) : Within8p f :=
  let ⟨C, hC, hg⟩ := hg
  ⟨C, hC, fun p t hp => le_trans (by exact_mod_cast h p t hp) (hg p t hp)⟩

theorem add (hf : Within8p f) (hg : Within8p g) : Within8p fun p t => f p t + g p t := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨A + B, add_nonneg hA hB, fun p t hp => ?_⟩
  rw [Nat.cast_add, add_mul]
  exact add_le_add (hf p t hp) (hg p t hp)

theorem const_mul (c : ℕ) (hf : Within8p f) : Within8p fun p t => c * f p t := by
  obtain ⟨A, hA, hf⟩ := hf
  refine ⟨c * A, by positivity, fun p t hp => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf p t hp) (Nat.cast_nonneg c)

end Within8p

/-- `1 ≤ cost8p`. -/
theorem one_le_cost8p {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : 1 ≤ cost8p p.L p.m t p.N := by
  have hL := h.one_le_L_real
  have hR := h.one_le_retained
  have hN := h.N_ge
  have hs := h.sqrtKN0_pos
  refine (le_cost8p_of_mul h zero_le_one ?_).trans_eq (one_mul _)
  have hN0 : (0 : ℝ) ≤ p.N := Nat.cast_nonneg _
  have : (p.N : ℝ) ≤ (p.L : ℝ) * (p.N : ℝ) * (retained p.L p.m : ℝ) := by
    have h1 : (p.N : ℝ) ≤ (p.L : ℝ) * (p.N : ℝ) := le_mul_of_one_le_left hN0 hL
    have h2 : (p.L : ℝ) * (p.N : ℝ) ≤ (p.L : ℝ) * (p.N : ℝ) * (retained p.L p.m : ℝ) :=
      le_mul_of_one_le_right (by positivity) hR
    linarith
  linarith

theorem within8p_one : Within8p fun _ _ => 1 :=
  ⟨1, zero_le_one, fun p t h => by simpa using one_le_cost8p h⟩

/-- `N 4^m ≤ cost8p`. -/
theorem N_mul_pow_le_cost8p {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) :
    (p.N : ℝ) * (4 : ℝ) ^ p.m ≤ cost8p p.L p.m t p.N := by
  have hL := h.one_le_L_real
  have hkey := sqrtKN0_mul_pow_le_retained h.m_le
  refine (le_cost8p_of_mul h zero_le_one ?_).trans_eq (one_mul _)
  have hN0 : (0 : ℝ) ≤ p.N := Nat.cast_nonneg _
  calc (p.N : ℝ) * (4 : ℝ) ^ p.m * sqrtKN0 p.L p.m
      = (p.N : ℝ) * (sqrtKN0 p.L p.m * (4 : ℝ) ^ p.m) := by ring
    _ ≤ (p.N : ℝ) * (retained p.L p.m : ℝ) := mul_le_mul_of_nonneg_left hkey hN0
    _ ≤ 1 * ((p.L : ℝ) * (p.N : ℝ) * (retained p.L p.m : ℝ)) := by
        have hNR : (0 : ℝ) ≤ (p.N : ℝ) * (retained p.L p.m : ℝ) := by positivity
        nlinarith

/-- `N (L + 1) ≤ 2 cost8p`. -/
theorem N_mul_le_cost8p {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) :
    (p.N : ℝ) * ((p.L : ℝ) + 1) ≤ 2 * cost8p p.L p.m t p.N := by
  have hL := h.one_le_L_real
  have hsR := sqrtKN0_le_retained h.m_le
  have hs := h.sqrtKN0_pos
  refine le_cost8p_of_mul h zero_le_two ?_
  have hN0 : (0 : ℝ) ≤ p.N := Nat.cast_nonneg _
  calc (p.N : ℝ) * ((p.L : ℝ) + 1) * sqrtKN0 p.L p.m
      ≤ (p.N : ℝ) * (2 * (p.L : ℝ)) * (retained p.L p.m : ℝ) := by
        gcongr
        linarith
    _ = 2 * ((p.L : ℝ) * (p.N : ℝ) * (retained p.L p.m : ℝ)) := by ring

theorem within8p_N_mul : Within8p fun p _ => p.N * (p.L + 1) :=
  ⟨2, by norm_num, fun p t h => by
    push_cast
    exact N_mul_le_cost8p h⟩

/-- The retained leaves: `retW L m ≤ cost8p`. -/
theorem within8p_ret : Within8p fun p _ => Sec2.retW p.L p.m := by
  refine ⟨1, zero_le_one, fun p t h => ?_⟩
  dsimp only
  rw [retW_eq_retained h.m_le]
  have hL := h.one_le_L_real
  have hN := h.N_ge
  refine le_cost8p_of_mul h zero_le_one ?_
  have hR0 : (0 : ℝ) ≤ (retained p.L p.m : ℝ) := Nat.cast_nonneg _
  calc (retained p.L p.m : ℝ) * sqrtKN0 p.L p.m ≤ (retained p.L p.m : ℝ) * (p.N : ℝ) :=
        mul_le_mul_of_nonneg_left hN hR0
    _ ≤ 1 * ((p.L : ℝ) * (p.N : ℝ) * (retained p.L p.m : ℝ)) := by
        have hNR : (0 : ℝ) ≤ (p.N : ℝ) * (retained p.L p.m : ℝ) := by positivity
        nlinarith

/-- The work for the bands: `retW L m + L 7^L` for each band. -/
theorem within8p_bands :
    Within8p fun p _ => p.nB * (Sec2.retW p.L p.m + p.L * 7 ^ p.L) := by
  refine ⟨4, by norm_num, fun p t h => ?_⟩
  have hL := h.one_le_L_real
  have hband := Theorem30.numBands_mul_le h.m_pos h.L_ge h.N_ge
  have h7 : (7 : ℝ) ^ p.L ≤ (retained p.L p.m : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left (by norm_num) p.L).trans (nine_pow_le_retained h.m_le)
  dsimp only
  rw [retW_eq_retained h.m_le]
  refine le_cost8p_of_mul h (by norm_num) ?_
  push_cast
  change (numBands p.L p.m p.N : ℝ) * _ * _ ≤ _
  have hR0 : (0 : ℝ) ≤ (retained p.L p.m : ℝ) := Nat.cast_nonneg _
  have hsum : (retained p.L p.m : ℝ) + (p.L : ℝ) * (7 : ℝ) ^ p.L
      ≤ 2 * (p.L : ℝ) * (retained p.L p.m : ℝ) := by
    have : (p.L : ℝ) * (7 : ℝ) ^ p.L ≤ (p.L : ℝ) * (retained p.L p.m : ℝ) :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    nlinarith
  calc (numBands p.L p.m p.N : ℝ) * ((retained p.L p.m : ℝ) + (p.L : ℝ) * (7 : ℝ) ^ p.L)
        * sqrtKN0 p.L p.m
      = ((numBands p.L p.m p.N : ℝ) * sqrtKN0 p.L p.m)
          * ((retained p.L p.m : ℝ) + (p.L : ℝ) * (7 : ℝ) ^ p.L) := by ring
    _ ≤ (2 * (p.N : ℝ)) * (2 * (p.L : ℝ) * (retained p.L p.m : ℝ)) :=
        mul_le_mul hband hsum (by positivity) (by positivity)
    _ = 4 * ((p.L : ℝ) * (p.N : ℝ) * (retained p.L p.m : ℝ)) := by ring

/-- The work for the boxes: `L` for each box of each tile, against the first term of `cost8p`. -/
theorem within8p_boxes : Within8p fun p t => p.L * (p.nB ^ 2 * (boxes p.L p.m t).card) := by
  refine ⟨4, by norm_num, fun p t h => ?_⟩
  have hs := h.sqrtKN0_pos
  have hM : (0 : ℝ) < (ThreeSumApsp.M p.L p.m : ℝ) := by
    rw [← sqrtKN0_sq]; positivity
  have htiles := Theorem30.tiles h.m_pos h.L_ge h.N_ge
  have hcount : ((boxes p.L p.m t).card : ℝ) ≤ ((p.m : ℝ) + 1) * tailBeta p.L p.m t := by
    unfold tailBeta
    exact_mod_cast lemma_29_count p.L p.m t h.L_ge h.t_le
  have hsecond : 0 ≤ (p.L : ℝ) * (p.N : ℝ) * (retained p.L p.m : ℝ) / sqrtKN0 p.L p.m := by
    positivity
  rw [cost8p_eq t p.N h.m_le]
  push_cast
  change (p.L : ℝ) * ((numBands p.L p.m p.N : ℝ) ^ 2 * _) ≤ _
  have hL0 : (0 : ℝ) ≤ p.L := Nat.cast_nonneg _
  have hkey : (p.L : ℝ) * ((numBands p.L p.m p.N : ℝ) ^ 2 * ((boxes p.L p.m t).card : ℝ))
      ≤ 4 * ((p.L : ℝ) * ((p.m : ℝ) + 1) * (tailBeta p.L p.m t / (ThreeSumApsp.M p.L p.m : ℝ))
        * (p.N : ℝ) ^ 2) := by
    calc (p.L : ℝ) * ((numBands p.L p.m p.N : ℝ) ^ 2 * ((boxes p.L p.m t).card : ℝ))
        ≤ (p.L : ℝ) * ((4 * (p.N : ℝ) ^ 2 / (ThreeSumApsp.M p.L p.m : ℝ))
            * (((p.m : ℝ) + 1) * tailBeta p.L p.m t)) := by
          gcongr
      _ = 4 * ((p.L : ℝ) * ((p.m : ℝ) + 1)
            * (tailBeta p.L p.m t / (ThreeSumApsp.M p.L p.m : ℝ)) * (p.N : ℝ) ^ 2) := by
          field_simp
  linarith

/-- **The pruned shared stage** runs within `cost8p`. -/
theorem within8p_sharedShapeP : Within8p fun p _ => Sec2.sharedShapeP p := by
  refine (((within8p_ret.const_mul 7).add (within8p_N_mul.const_mul 14)).add
    (within8p_bands.const_mul 7)).of_le fun p t h => ?_
  have hshape := sharedShapeP_le_ret p h.m_le
  have hN := h.one_le_N
  have hNL : (p.N + 1) * (p.L + 1) ≤ 2 * (p.N * (p.L + 1)) := by
    rw [Nat.add_one_mul p.N]
    have : p.L + 1 ≤ p.N * (p.L + 1) := Nat.le_mul_of_pos_left _ hN
    omega
  generalize Sec2.retW p.L p.m = R at *
  generalize p.nB * (R + p.L * 7 ^ p.L) = B at *
  generalize p.N * (p.L + 1) = X at *
  omega

/-- The time for a tile is `O(L)` for each box (as in `Time.lean`). -/
private theorem exists_tTile_le' : ∃ c : ℕ, ∀ L m t : ℕ, 1 ≤ L → m ≤ L →
    tTile L m t + 120 ≤ c * (L * (boxes L m t).card) := by
  refine ⟨2000, fun L m t hL1 hmL => ?_⟩
  have hcard := succ_le_card_boxes (t := t) hmL
  have hstarts : (m - t + 1) * (tNineFirst L + 120) ≤ (boxes L m t).card * (tNineFirst L + 120) :=
    Nat.mul_le_mul_right _ hcard
  rw [tTile_eq]
  simp only [tFillStep, tFillRound, tStarFirst, tHorner, tSumTen, tLookup, tInsert, tNineNext,
    tNewRoot, tNineFirst] at hstarts ⊢
  generalize (boxes L m t).card = b at *
  have hb : b ≤ L * b := Nat.le_mul_of_pos_left _ hL1
  rw [show b * (30 * L + 30 + 120) = 30 * (L * b) + 150 * b by ring] at hstarts
  rw [show b * (50 * L + 30 + (20 * L + 10) + (10 * (20 * L + 12 + 40) + 30) + (220 * L + 20)
    + (90 * L + 60) + 120) = 580 * (L * b) + 790 * b by ring]
  omega

/-- **The tries of all tiles** are built within `cost8p`. -/
theorem within8p_tAllTiles : Within8p fun p t => tAllTiles p.L p.m t p.nB := by
  obtain ⟨c, hc⟩ := exists_tTile_le'
  refine ((within8p_boxes.const_mul c).add (within8p_one.const_mul 30)).of_le fun p t h => ?_
  have htile := hc p.L p.m t h.L_pos h.m_le
  have hn : p.nB ≤ p.nB ^ 2 := Nat.le_self_pow (by norm_num) _
  calc tAllTiles p.L p.m t p.nB
      = p.nB ^ 2 * (tTile p.L p.m t + 80) + p.nB * 40 + 30 := by simp only [tAllTiles]; ring
    _ ≤ p.nB ^ 2 * (tTile p.L p.m t + 80) + p.nB ^ 2 * 40 + 30 := by gcongr
    _ = p.nB ^ 2 * (tTile p.L p.m t + 120) + 30 := by ring
    _ ≤ p.nB ^ 2 * (c * (p.L * (boxes p.L p.m t).card)) + 30 := by gcongr
    _ = c * (p.L * (p.nB ^ 2 * (boxes p.L p.m t).card)) + 30 * 1 := by ring

/-- **The preprocessing with pruned encodings** takes `O(cost8p)` steps.  `c` is the constant of the
shared stage. -/
theorem exists_tPreCore_le_p (c : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t : ℕ), Hyp30 p t →
    (tPreCoreP c p t : ℝ) ≤ C * cost8p p.L p.m t p.N :=
  (((within8p_sharedShapeP.const_mul c).add within8p_tAllTiles).add
    (within8p_one.const_mul 300)).of_le fun _ _ _ => le_of_eq (by simp [tPreCoreP])

end Light.Sec4
end
end

section
-- Source module: ThreeSumApsp.Pruned.CostsP
@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

section
variable (G : RatParams)

variable {G} in
theorem CostsWithinP.hyp {C : ℝ} {N D₀ : ℕ} {tp tq : ℝ} (h : CostsWithinP G C N D₀ tp tq)
    (hm : G.m₀ ≤ logFour D₀) : G.Hyp N D₀ :=
  (h.above hm).1

variable {G} in
theorem CostsWithinP.pre_le {C : ℝ} {N D₀ : ℕ} {tp tq : ℝ} (h : CostsWithinP G C N D₀ tp tq)
    (hm : G.m₀ ≤ logFour D₀) : G.preCostP N D₀ ≤ C * tp :=
  (h.above hm).2.1

variable {G} in
theorem CostsWithinP.query_le {C : ℝ} {N D₀ : ℕ} {tp tq : ℝ} (h : CostsWithinP G C N D₀ tp tq)
    (hm : G.m₀ ≤ logFour D₀) : G.queryCost D₀ ≤ C * tq :=
  (h.above hm).2.2

/-- From the threshold on the preprocessing takes `O(cost8p)` steps. -/
theorem exists_tPre31_le_cost8p (c0 : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N D₀ : ℕ, 1 ≤ N →
    G.m₀ ≤ logFour D₀ → G.Hyp N D₀ → (tPre31P c0 G N D₀ : ℝ) ≤ K * G.preCostP N D₀ := by
  obtain ⟨k, hk⟩ := exists_tPre31_le_setup G
  obtain ⟨Cp, hCp0, hCp⟩ := exists_tPreCore_le_p c0
  refine ⟨k * 5 + Cp, by positivity, fun N D₀ hN hm h => ?_⟩
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL0 : (0 : ℝ) ≤ (G.L (logFour D₀) : ℝ) := by positivity
  have hcore : (tPreCoreP c0 (parOf G N D₀) (switchOf31 G D₀) : ℝ)
      ≤ Cp * G.preCostP N D₀ := hCp (parOf G N D₀) (switchOf31 G D₀) h
  have hNF : (N : ℝ) * (4 : ℝ) ^ logFour D₀ ≤ G.preCostP N D₀ := N_mul_pow_le_cost8p h
  have hNL : (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) ≤ 2 * G.preCostP N D₀ := N_mul_le_cost8p h
  have hsetup : (tPre31P c0 G N D₀ : ℝ)
      ≤ k * ((G.L (logFour D₀) : ℝ) + 1 + N * (4 : ℝ) ^ logFour D₀ + N)
        + (tPreCoreP c0 (parOf G N D₀) (switchOf31 G D₀) : ℝ) := by exact_mod_cast hk c0 N D₀ hm
  have hL : (G.L (logFour D₀) : ℝ) + 1 ≤ (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) :=
    le_mul_of_one_le_left (by positivity) hN'
  have hNle : (N : ℝ) ≤ (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hsum : (k : ℝ) * ((G.L (logFour D₀) : ℝ) + 1 + N * (4 : ℝ) ^ logFour D₀ + N)
      ≤ k * (5 * G.preCostP N D₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **The time of the preprocessing** is at most a constant times every bound tp ≥ 1 that, from the
threshold on, dominates `cost8p`. -/
theorem exists_tPre31_le_p {C : ℝ} (hC : 0 ≤ C) (c0 : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ}, CostsWithinP G C N D₀ tp tq → (tPre31P c0 G N D₀ : ℝ) ≤ A * tp := by
  obtain ⟨K, hK0, hK⟩ := exists_tPre31_le_cost8p G c0
  obtain ⟨A, hA0, hA⟩ := exists_le_of_small_of_large G hC
    (S := ((20 * G.m₀ + 50 : ℕ) : ℝ)) (by positivity) hK0
  refine ⟨A, hA0, fun {N D₀ tp tq} h =>
    hA D₀ _ tp _ h.one_le_pre h.pre_le (fun hm => ?_) fun hm => ?_⟩
  · have hsmall : tPre31P c0 G N D₀ ≤ 20 * G.m₀ + 50 := by
      unfold tPre31P tLog4
      rw [if_pos hm]
      omega
    exact_mod_cast hsmall
  · have := hK N D₀ h.one_le_N hm (h.hyp hm)
    have : (0 : ℝ) ≤ ((20 * G.m₀ + 50 : ℕ) : ℝ) := by positivity
    linarith

/-- **The time of a query** is at most a constant times every bound tq ≥ 1 that, from the threshold
on, dominates the cost L ∑ α_d of Theorem 30. -/
theorem exists_tQuery31_le_p {C : ℝ} (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ}, CostsWithinP G C N D₀ tp tq → (tQuery31 G D₀ : ℝ) ≤ A * tq := by
  obtain ⟨K, hK0, hK⟩ := exists_tQueryAt_le
  obtain ⟨A, hA0, hA⟩ := exists_le_of_small_of_large G hC
    (S := ((40 * 4 ^ G.m₀ + 40 : ℕ) : ℝ)) (by positivity) hK0
  refine ⟨A, hA0, fun {N D₀ tp tq} h =>
    hA D₀ _ tq _ h.one_le_query h.query_le (fun hm => ?_) fun hm => ?_⟩
  · have hD := (Nat.clog_le_iff_le_pow (by norm_num)).1 hm.le
    have hsmall : tQuery31 G D₀ ≤ 40 * 4 ^ G.m₀ + 40 := by
      unfold tQuery31 tIpAt
      rw [if_pos hm]
      omega
    exact_mod_cast hsmall
  · have hquery : (tQueryAt (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) : ℝ)
        ≤ K * G.queryCost D₀ :=
      hK (parOf G N D₀) (switchOf31 G D₀) (h.hyp hm)
    have htime :
        tQuery31 G D₀ = tQueryAt (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) + 20 := by
      unfold tQuery31
      rw [if_neg (not_lt.2 hm)]
    have h40 : (20 : ℝ) ≤ ((40 * 4 ^ G.m₀ + 40 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [htime]
    push_cast at h40 ⊢
    linarith

end

/-- **The time of the offline routine**, with k further steps, is at most a constant times
tp + w tq, for all bounds that dominate `cost8p` and the cost of a query. -/
theorem exists_tOffline32_le_p (G : RatParams) {C : ℝ} (hC : 0 ≤ C) (c0 k : ℕ) : ∃ A : ℝ,
    ∀ {N D₀ : ℕ} {tp tq : ℝ} (w : ℕ), CostsWithinP G C N D₀ tp tq →
      (tOffline32P c0 G N D₀ w : ℝ) + k ≤ A * (tp + w * tq) := by
  obtain ⟨Ap, hAp0, hAp⟩ := exists_tPre31_le_p G hC c0
  obtain ⟨Aq, hAq0, hAq⟩ := exists_tQuery31_le_p G hC
  refine ⟨(Ap + 20 + k) + (Aq + 30), fun {N D₀ tp tq} w h => ?_⟩
  have hpre := hAp h
  have hquery := hAq h
  have htp := h.one_le_pre
  have htq := h.one_le_query
  have hw : (0 : ℝ) ≤ (w : ℝ) := by positivity
  have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hwtq : 0 ≤ (w : ℝ) * tq := mul_nonneg hw (by linarith)
  have htime : (tOffline32P c0 G N D₀ w : ℝ)
      = (tPre31P c0 G N D₀ : ℝ) + (w : ℝ) * ((tQuery31 G D₀ : ℝ) + 30) + 20 := by
    simp only [tOffline32P]
    push_cast
    ring
  have hfirst : (tPre31P c0 G N D₀ : ℝ) + 20 + k ≤ (Ap + 20 + k) * tp := by
    linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 20 + (k : ℝ)) htp]
  have hsecond : (w : ℝ) * ((tQuery31 G D₀ : ℝ) + 30) ≤ (Aq + 30) * ((w : ℝ) * tq) := by
    calc (w : ℝ) * ((tQuery31 G D₀ : ℝ) + 30) ≤ (w : ℝ) * ((Aq + 30) * tq) :=
          mul_le_mul_of_nonneg_left (by linarith) hw
      _ = (Aq + 30) * ((w : ℝ) * tq) := by ring
  have hcross₁ : 0 ≤ (Ap + 20 + k) * ((w : ℝ) * tq) := mul_nonneg (by positivity) hwtq
  have hcross₂ : 0 ≤ (Aq + 30) * tp := mul_nonneg (by positivity) (by linarith)
  rw [htime]
  linarith

end Light.Sec4
end
end

section
-- Source module: ThreeSumApsp.Filter.ThinCosts
@[expose] public section

namespace ThreeSumApsp

/-- `Γ(212733/10000, 111731/10⁶) > 0.0703531` (the value is `0.07035314036…`). -/
theorem GammaOfF_gt : 0.0703531 < GammaOf cF θF := by
  refine lt_of_mul_lt_mul_right ?_ log_four_pos.le
  rw [GammaOfF_eq]
  have h1 := logF_a; have h2 := logF_b; have h3 := logF_c; have h4 := logF_9
  have h5 := logF_4
  simp only [Set.mem_Icc] at *
  linarith

/-- `q(111731/10⁶) < 0.4296471` (the value is `0.42964704490…`). -/
theorem qOfF_lt : qOf θF < 0.4296471 :=
  lt_of_le_of_lt (qOf_le (-3) (r := 0.42964706)) (by norm_num)

end ThreeSumApsp
end
end

section
-- Source module: ThreeSumApsp.Filter.ThinRegime
@[expose] public section

open ThreeSumApsp

namespace Light.Filter

open ThreeSumApsp.Spec Light.Sec4

theorem levelsOf_F (m : ℕ) : levelsOf cF m = ratParamsF.L m := by
  have h := levelsOf_div 212733 m (b := 10000) (by norm_num)
  rw [show ((212733 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) = cF by norm_num] at h
  rw [h]
  rfl

theorem switchOf_F (m : ℕ) : switchOf θF m = ratParamsF.t m := by
  have h := switchOf_div 111731 m (q := 1000000) (by norm_num)
  rw [show ((111731 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) = θF by norm_num] at h
  rw [h]
  rfl

section bounds

variable {N D₀ : ℕ}

/-- `D^1249 ≤ N^71` gives `D ≤ N^{71/1249}`. -/
theorem le_rpow_of_pow_leF (h : D₀ ^ 1249 ≤ N ^ 71) : (D₀ : ℝ) ≤ (N : ℝ) ^ (71 / 1249 : ℝ) := by
  have h' : (D₀ : ℝ) ^ 1249 ≤ (N : ℝ) ^ 71 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow]; exact Nat.cast_le.2 h
  have h2 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) h' (by norm_num : (0 : ℝ) ≤ ((1249 : ℕ) : ℝ)⁻¹)
  have e1 : ((D₀ : ℝ) ^ 1249) ^ (((1249 : ℕ) : ℝ)⁻¹) = (D₀ : ℝ) :=
    Real.pow_rpow_inv_natCast (x := (D₀ : ℝ)) (n := 1249) (Nat.cast_nonneg _) (by norm_num)
  rw [e1, ← Real.rpow_natCast (N : ℝ) 71, ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
  convert h2 using 2
  norm_num

/-- `D^1249 ≤ N^71` gives `D ≤ N`. -/
theorem le_of_pow_leF (h : D₀ ^ 1249 ≤ N ^ 71) : D₀ ≤ N := by
  rcases Nat.eq_zero_or_pos D₀ with rfl | hD
  · exact Nat.zero_le _
  have h5 : D₀ ^ 71 ≤ N ^ 71 := (Nat.pow_le_pow_right hD (by norm_num)).trans h
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h5

theorem one_le_of_pow_leF (hD : 1 ≤ D₀) (h : D₀ ^ 1249 ≤ N ^ 71) : 1 ≤ N :=
  hD.trans (le_of_pow_leF h)

theorem one_le_preBoundF (hD : 1 ≤ D₀) (h : D₀ ^ 1249 ≤ N ^ 71) : 1 ≤ preBoundF N D₀ := by
  have hDR : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD
  have hDN : (D₀ : ℝ) ≤ N := by exact_mod_cast le_of_pow_leF h
  have hlog := Real.log_nonneg hDR
  unfold preBoundF
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _), one_mul]
  have h1 : (D₀ : ℝ) ^ (0.0703531 : ℝ) ≤ D₀ := by
    calc (D₀ : ℝ) ^ (0.0703531 : ℝ) ≤ (D₀ : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hDR (by norm_num)
      _ = D₀ := Real.rpow_one _
  have h2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h3 : (1 : ℝ) ≤ (Real.log D₀ + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h4 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * (Real.log D₀ + 1) ^ 2 :=
    le_mul_of_one_le_right (by positivity) h3
  linarith

theorem one_le_queryBoundF (hD : 1 ≤ D₀) : 1 ≤ queryBoundF D₀ := by
  have hDR : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD
  have hlog := Real.log_nonneg hDR
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hDR (by norm_num)) (by linarith)

theorem le_preBoundF {γ : ℝ} (hD : 1 ≤ D₀) (hγ : 0.0703531 ≤ γ) :
    (N : ℝ) ^ 2 * Real.log (D₀ : ℝ) ^ 2 / (D₀ : ℝ) ^ γ ≤ preBoundF N D₀ := by
  have hDR : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD
  have hlog := Real.log_nonneg hDR
  have hsq : Real.log (D₀ : ℝ) ^ 2 ≤ (Real.log D₀ + 1) ^ 2 := pow_le_pow_left₀ hlog (by linarith) 2
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity))
    (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hDR hγ)

theorem le_queryBoundF {q : ℝ} (hD : 1 ≤ D₀) (hq : q ≤ 0.4296471) :
    (D₀ : ℝ) ^ q * Real.log (D₀ : ℝ) ≤ queryBoundF D₀ := by
  have hDR : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD
  have hlog := Real.log_nonneg hDR
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hDR hq) (by linarith) hlog (by positivity)

end bounds

/-- **The regime `D^1249 ≤ N^71`.** There is a constant with which, on these inputs, the two bounds
dominate the pruned cost of the preprocessing and the cost of a query of Theorem 30 at
`L = ⌈212733 m/10000⌉` and `t = ⌈111731 m/10⁶⌉` from the threshold on. -/
theorem regimeF : ∃ C : ℝ, 0 ≤ C ∧ ∀ N D₀ : ℕ, 1 ≤ D₀ → D₀ ^ 1249 ≤ N ^ 71 →
    CostsWithinP ratParamsF C N D₀ (preBoundF N D₀) (queryBoundF D₀) := by
  obtain ⟨hC, hcost⟩ := Classical.choose_spec (Classical.choose_spec
    (CorollaryP.costs admissibleF))
  refine ⟨costsFC, hC, fun N D₀ hD hN => ⟨one_le_of_pow_leF hD hN, hD, le_of_pow_leF hN,
    one_le_preBoundF hD hN, one_le_queryBoundF hD, fun hm => ?_⟩⟩
  have hm' : max costsFm 1 ≤ logFour D₀ := hm
  have hm1 : 1 ≤ logFour D₀ := le_trans (le_max_right _ _) hm'
  obtain ⟨hfit, hpre, hquery⟩ := hcost D₀ N (logFour D₀) (two_le_of_clog hm1)
    (le_rpow_of_pow_leF hN) (ceil_logb_four D₀).symm (le_trans (le_max_left _ _) hm')
  rw [levelsOf_F] at hfit hpre hquery
  rw [switchOf_F] at hpre hquery
  exact ⟨⟨hm1, RatParams.ten_le_L _ _, RatParams.t_le _ _, hfit⟩,
    hpre.trans (mul_le_mul_of_nonneg_left (le_preBoundF hD GammaOfF_gt.le) hC),
    hquery.trans (mul_le_mul_of_nonneg_left (le_queryBoundF hD qOfF_lt.le) hC)⟩

end Light.Filter
end
end

section
-- Source module: ThreeSumApsp.Filter.ThinAll
@[expose] public section

namespace Light.Filter

open ThreeSumApsp ThreeSumApsp.Spec Light.Sec4

section need

variable {lim : Limits} {N D₀ w U fr d : ℕ}

end need

/-- **The time of allInstancesF in the regime.** -/
theorem allInstancesTimeF_le (c : ℕ) : ∃ C : ℝ, ∀ N D₀ w U : ℕ, 1 ≤ D₀ → D₀ ^ 1249 ≤ N ^ 71 →
    (allInstancesTimeF c [N, D₀, w, U] : ℝ)
      ≤ C * ((w : ℝ) * queryBoundF D₀ + preBoundF N D₀) := by
  obtain ⟨C, hC, hreg⟩ := regimeF
  obtain ⟨A, hA⟩ := exists_tOffline32_le_p ratParamsF hC c 30000
  refine ⟨A, fun N D₀ w U hD hN => ?_⟩
  have htime : (allInstancesTimeF c [N, D₀, w, U] : ℝ)
      = (tOffline32P c ratParamsF N D₀ w : ℝ) + (30000 : ℕ) := by
    simp only [allInstancesTimeF, if_pos hN]
    push_cast
    ring
  rw [htime]
  refine (hA w (hreg N D₀ hD hN)).trans (le_of_eq ?_)
  ring

private theorem allInstancesTimeF_mono (c N D₀ : ℕ) {w w' : ℕ} (U U' : ℕ) (hw : w ≤ w') :
    allInstancesTimeF c [N, D₀, w, U] ≤ allInstancesTimeF c [N, D₀, w', U'] := by
  change 30000 + (if D₀ ^ 1249 ≤ N ^ 71 then tOffline32P c ratParamsF N D₀ w
      else 40 * ((w + 1) * (D₀ + 1)))
    ≤ 30000 + (if D₀ ^ 1249 ≤ N ^ 71 then tOffline32P c ratParamsF N D₀ w'
      else 40 * ((w' + 1) * (D₀ + 1)))
  split_ifs
  · unfold tOffline32P
    have := Nat.mul_le_mul_right (tQuery31 ratParamsF D₀ + 30) hw
    omega
  · have := Nat.mul_le_mul_right (D₀ + 1) (show w + 1 ≤ w' + 1 by omega)
    omega

private theorem le_pow_eightyF {Q x : ℕ} (hQ : 1 ≤ Q) (i : ℕ) (hi : i ≤ 80) (h : x ≤ Q ^ i) :
    x ≤ Q ^ 80 :=
  h.trans (Nat.pow_le_pow_right hQ hi)

private theorem two_pow_absorbF {a R : ℕ} (hR : 1 ≤ R) (ha : 1 ≤ a) :
    2 ^ 22 * R + a ≤ 2 ^ (22 + a) * R := by
  have hx : a < 2 ^ a := Nat.lt_two_pow_self
  have h2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  rw [pow_add]
  generalize 2 ^ a = x at *
  have haR : a ≤ x * R := le_trans hx.le (Nat.le_mul_of_pos_right _ hR)
  have hsum : 2 ^ 22 + x ≤ 2 ^ 22 * x := by nlinarith
  have := Nat.mul_le_mul_right R hsum
  rw [Nat.add_mul] at this
  nlinarith

section summands

variable {N D U Q : ℕ}

private theorem wordNeedF_le (hN : N + 1 ≤ Q) (hD : D ≤ Q) (hU : U ≤ Q) :
    wordNeedF N D U ≤ 2 ^ (22 + ratParamsF.m₀) * Q ^ 80 := by
  have hQ : 1 ≤ Q := by omega
  have hN' : N ≤ Q := by omega
  have h1 : 1 ≤ Q ^ 80 := Nat.one_le_pow _ _ hQ
  have hD1 : D ≤ Q ^ 80 := le_pow_eightyF hQ 1 (by norm_num) (by simpa using hD)
  have hND : N * D ≤ Q ^ 80 := le_pow_eightyF hQ 2 (by norm_num) <|
    calc N * D ≤ Q * Q := by gcongr
      _ = Q ^ 2 := by ring
  have hDUU : D * (U * U) ≤ Q ^ 80 := le_pow_eightyF hQ 3 (by norm_num) <|
    calc D * (U * U) ≤ Q * (Q * Q) := by gcongr
      _ = Q ^ 3 := by ring
  have hvalue : ((N + 1) ^ 5) ^ 3 * (U * U) ≤ Q ^ 80 := le_pow_eightyF hQ 17 (by norm_num) <|
    calc ((N + 1) ^ 5) ^ 3 * (U * U) ≤ (Q ^ 5) ^ 3 * (Q * Q) := by gcongr
      _ = Q ^ 17 := by ring
  have henc : (N + 1) ^ 5 * U ≤ Q ^ 80 := le_pow_eightyF hQ 6 (by norm_num) <|
    calc (N + 1) ^ 5 * U ≤ Q ^ 5 * Q := by gcongr
      _ = Q ^ 6 := by ring
  have hpow : (N + 1) ^ 5 ≤ Q ^ 80 := le_pow_eightyF hQ 5 (by norm_num) (by gcongr)
  have hN5D : N ^ 71 * D ≤ Q ^ 80 := le_pow_eightyF hQ 72 (by norm_num) <|
    calc N ^ 71 * D ≤ Q ^ 71 * Q := by gcongr
      _ = Q ^ 72 := by ring
  have hN5 : N ^ 71 ≤ Q ^ 80 := le_pow_eightyF hQ 71 (by norm_num) (by gcongr)
  have habs := two_pow_absorbF (a := ratParamsF.m₀) h1 ratParamsF.hm₀
  unfold wordNeedF
  generalize Q ^ 80 = R at *
  omega

private theorem cells_leF (hN : N + 1 ≤ Q) (hD : D ≤ Q) :
    4 + N + 8 * (N * D) + 222 * ((N + 1) ^ 5) ^ 4 ≤ 2 ^ (22 + ratParamsF.m₀) * Q ^ 80 := by
  have hQ : 1 ≤ Q := by omega
  have hN' : N ≤ Q := by omega
  have h1 : 1 ≤ Q ^ 80 := Nat.one_le_pow _ _ hQ
  have hN1 : N ≤ Q ^ 80 := le_pow_eightyF hQ 1 (by norm_num) (by simpa using hN')
  have hND : N * D ≤ Q ^ 80 := le_pow_eightyF hQ 2 (by norm_num) <|
    calc N * D ≤ Q * Q := by gcongr
      _ = Q ^ 2 := by ring
  have hblock : ((N + 1) ^ 5) ^ 4 ≤ Q ^ 80 := le_pow_eightyF hQ 20 (by norm_num) <|
    calc ((N + 1) ^ 5) ^ 4 ≤ (Q ^ 5) ^ 4 := by gcongr
      _ = Q ^ 20 := by ring
  have habs := two_pow_absorbF (a := ratParamsF.m₀) h1 ratParamsF.hm₀
  generalize Q ^ 80 = R at *
  omega

private theorem depth_leF (hQ : 1 ≤ Q) (hD : D ≤ Q) :
    88 * D + 12 ≤ 2 ^ (22 + ratParamsF.m₀) * Q ^ 80 := by
  have h1 : 1 ≤ Q ^ 80 := Nat.one_le_pow _ _ hQ
  have hD1 : D ≤ Q ^ 80 := le_pow_eightyF hQ 1 (by norm_num) (by simpa using hD)
  have habs := two_pow_absorbF (a := ratParamsF.m₀) h1 ratParamsF.hm₀
  generalize Q ^ 80 = R at *
  omega

end summands

private theorem le_prod_fourF {a b c e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    a ≤ a * (b * (c * e)) ∧ b ≤ a * (b * (c * e)) ∧ e ≤ a * (b * (c * e)) :=
  ⟨Nat.le_mul_of_pos_right a (by positivity),
    (Nat.le_mul_of_pos_right b (by positivity)).trans (Nat.le_mul_of_pos_left _ ha),
    ((Nat.le_mul_of_pos_left e hc).trans (Nat.le_mul_of_pos_left _ hb)).trans
      (Nat.le_mul_of_pos_left _ ha)⟩

/-- The need is polynomial in the parameters. -/
theorem allInstancesNeedF_poly : PolyNeedN allInstancesNeedF := by
  refine ⟨22 + ratParamsF.m₀, 80, fun ps => ?_⟩
  match ps with
  | [N, D, w, U] =>
    obtain ⟨hN, hD, hU⟩ := le_prod_fourF N.succ_pos D.succ_pos w.succ_pos U.succ_pos
    rw [show polyBound (22 + ratParamsF.m₀) 80 [N, D, w, U] =
      2 ^ (22 + ratParamsF.m₀) * ((N + 1) * ((D + 1) * ((w + 1) * (U + 1)))) ^ 80 by
        simp [polyBound]]
    generalize (N + 1) * ((D + 1) * ((w + 1) * (U + 1))) = Q at *
    exact ⟨wordNeedF_le hN (by omega) (by omega), cells_leF hN (by omega),
      depth_leF (by omega) (by omega)⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- **The pruned thin product, for programs of the light language**: on the inputs with
`D^1249 ≤ N^71`, the wanted entries are computed in time
`O(w D^{0.4296471} (log D + 1) + N² (log D + 1)²/D^{0.0703531})`. -/
theorem claim_thinProductF : ∀ c : ℝ, ∃ (C : ℝ) (T : ℕ → ℕ → ℕ → ℝ → ℝ),
    lightModel.thinProduct T ∧ ∀ (N D w : ℕ) (u : ℝ), 1 ≤ D → D ^ 1249 ≤ N ^ 71 →
      u ≤ (N : ℝ) ^ c → T N D w u ≤ C * ((w : ℝ) * queryBoundF D + preBoundF N D) := by
  intro _
  obtain ⟨C, hC⟩ := allInstancesTimeF_le cShared30
  refine ⟨C, fun N D₀ w _ => (allInstancesTimeF cShared30 [N, D₀, w, 0] : ℝ),
    ⟨_, _, _, _, allInstancesNeedF_poly, allInstancesF_programF,
      fun N D₀ w w' U u _ _ _ hw _ => ?_⟩,
    fun N D₀ w u hD hN _ => hC N D₀ w 0 hD hN⟩
  change (allInstancesTimeF cShared30 [N, D₀, w, U] : ℝ) ≤
      (allInstancesTimeF cShared30 [N, D₀, w', 0] : ℝ)
  exact_mod_cast allInstancesTimeF_mono cShared30 N D₀ U 0 hw

end Light.Filter
end
end

section
-- Source module: ThreeSumApsp.Filter.ThinLop
@[expose] public section

open ThreeSumApsp

namespace Light.Filter

open Light.Sec3 Light.Sec4

/-- `log D + 1 ≤ (1 + 1/log 2) log D` for `D ≥ 2`. -/
private theorem log_add_one_leF {D : ℕ} (hD : 2 ≤ D) :
    Real.log D + 1 ≤ (1 + 1 / Real.log 2) * Real.log D := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log D :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hD)
  have : 1 ≤ Real.log D / Real.log 2 := (one_le_div h2).2 hlog
  have e : (1 + 1 / Real.log 2) * Real.log D = Real.log D + Real.log D / Real.log 2 := by ring
  linarith

end Light.Filter
end
end

section
open ThreeSumApsp
open Light
open Light.Filter
open Light.Sec3 Light.Sec4
theorem lopCountF_solution_test : ∃ (C : ℝ) (T : ℕ → ℕ → ℕ → ℝ), LopSolvedIn lopCountTask T ∧
    ∀ n D w : ℕ, 2 ≤ D → D ^ 1249 ≤ n ^ 71 →
      T n D w ≤ C * ((n : ℝ) ^ 2 * Real.log D ^ 2 / (D : ℝ) ^ (0.0703531 : ℝ)
        + (w : ℝ) * (D : ℝ) ^ (0.4296471 : ℝ) * Real.log D + (n : ℝ) * D + w + 1) := by
  obtain ⟨C₁, hlop⟩ := claim_lopCountFromThinProduct
  obtain ⟨C, T, hT, hb⟩ := claim_thinProductF 0
  set a : ℝ := 1 + 1 / Real.log 2 with ha
  have ha1 : 1 ≤ a := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ 1 / Real.log 2 := by positivity
    linarith
  set C' : ℝ := max C 0
  refine ⟨C' * a ^ 2 + |C₁|, _, hlop T hT, fun n D w hD hDn => ?_⟩
  have hD1 : 1 ≤ D := by omega
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hDR
  have hla := log_add_one_leF hD
  have hT1 := hb n D w 1 hD1 hDn (by rw [Real.rpow_zero])
  -- the shapes
  set X : ℝ := (n : ℝ) ^ 2 * Real.log D ^ 2 / (D : ℝ) ^ (0.0703531 : ℝ)
  set Y : ℝ := (w : ℝ) * (D : ℝ) ^ (0.4296471 : ℝ) * Real.log D
  have hDγ : 0 < (D : ℝ) ^ (0.0703531 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hDq : 0 ≤ (D : ℝ) ^ (0.4296471 : ℝ) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hq : (w : ℝ) * queryBoundF D ≤ a * Y := by
    unfold queryBoundF
    calc (w : ℝ) * ((D : ℝ) ^ (0.4296471 : ℝ) * (Real.log D + 1))
        ≤ (w : ℝ) * ((D : ℝ) ^ (0.4296471 : ℝ) * (a * Real.log D)) := by gcongr
      _ = a * Y := by simp only [Y]; ring
  have hp : preBoundF n D ≤ a ^ 2 * X := by
    unfold preBoundF
    have hsq : (Real.log D + 1) ^ 2 ≤ (a * Real.log D) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hla 2
    calc (n : ℝ) ^ 2 * (Real.log D + 1) ^ 2 / (D : ℝ) ^ (0.0703531 : ℝ)
        ≤ (n : ℝ) ^ 2 * (a * Real.log D) ^ 2 / (D : ℝ) ^ (0.0703531 : ℝ) := by gcongr
      _ = a ^ 2 * X := by simp only [X]; ring
  have haa : a ≤ a ^ 2 := by nlinarith
  have hS0 : 0 ≤ (w : ℝ) * queryBoundF D + preBoundF n D := by
    have := one_le_queryBoundF (D₀ := D) hD1
    have : 0 ≤ preBoundF n D := by unfold preBoundF; positivity
    positivity
  have hTle : T n D w 1 ≤ C' * (a ^ 2 * (X + Y)) := by
    calc T n D w 1 ≤ C * ((w : ℝ) * queryBoundF D + preBoundF n D) := hT1
      _ ≤ C' * ((w : ℝ) * queryBoundF D + preBoundF n D) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
      _ ≤ C' * (a ^ 2 * (X + Y)) := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          nlinarith
  have hrest : (0 : ℝ) ≤ (n : ℝ) * D + w + 1 := by positivity
  have h1 : C₁ * ((n : ℝ) * D + w + 1) ≤ |C₁| * ((n : ℝ) * D + w + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hrest
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hA : 0 ≤ C' * a ^ 2 := by positivity
  have hfinal : C' * (a ^ 2 * (X + Y)) + |C₁| * ((n : ℝ) * D + w + 1)
      ≤ (C' * a ^ 2 + |C₁|) * (X + Y + (n : ℝ) * D + w + 1) := by
    have e : (C' * a ^ 2 + |C₁|) * (X + Y + (n : ℝ) * D + w + 1)
        = C' * (a ^ 2 * (X + Y)) + |C₁| * ((n : ℝ) * D + w + 1)
          + C' * a ^ 2 * ((n : ℝ) * D + w + 1) + |C₁| * (X + Y) := by ring
    rw [e]
    have : 0 ≤ C' * a ^ 2 * ((n : ℝ) * D + w + 1) := mul_nonneg hA hrest
    have : 0 ≤ |C₁| * (X + Y) := by positivity
    linarith
  calc T n D w 1 + C₁ * ((n : ℝ) * D + w + 1)
      ≤ C' * (a ^ 2 * (X + Y)) + |C₁| * ((n : ℝ) * D + w + 1) := by linarith
    _ ≤ (C' * a ^ 2 + |C₁|) * (X + Y + (n : ℝ) * D + w + 1) := hfinal
    _ = (C' * a ^ 2 + |C₁|) * ((n : ℝ) ^ 2 * Real.log D ^ 2 / (D : ℝ) ^ (0.0703531 : ℝ)
          + (w : ℝ) * (D : ℝ) ^ (0.4296471 : ℝ) * Real.log D + (n : ℝ) * D + w + 1) := rfl
end



/-! ## BX_A: the time bound in the form needed by lemma_7 -/

namespace Sol_BX_L7.A

open Light Light.Filter Light.Sec4 ThreeSumApsp

theorem log_add_one_le {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x + 1 ≤ (1 / ε + 1) * x ^ ε := by
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have h2 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have h3 : x ^ ε / ε = (1 / ε) * x ^ ε := by field_simp
  nlinarith

theorem query_le {D : ℕ} (hD : 1 ≤ D) :
    queryBoundF D ≤ (1 / (0.0073529 : ℝ) + 1) * (D : ℝ) ^ ((437 : ℝ) / 1000) := by
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hpos : (0 : ℝ) < D := by linarith
  have hl := log_add_one_le hx (ε := 0.0073529) (by norm_num)
  have hr : (D : ℝ) ^ ((437 : ℝ) / 1000)
      = (D : ℝ) ^ (0.4296471 : ℝ) * (D : ℝ) ^ (0.0073529 : ℝ) := by
    rw [← Real.rpow_add hpos]; norm_num
  unfold queryBoundF
  rw [hr]
  have hp : 0 ≤ (D : ℝ) ^ (0.4296471 : ℝ) := Real.rpow_nonneg hpos.le _
  calc (D : ℝ) ^ (0.4296471 : ℝ) * (Real.log D + 1)
      ≤ (D : ℝ) ^ (0.4296471 : ℝ) * ((1 / (0.0073529 : ℝ) + 1) * (D : ℝ) ^ (0.0073529 : ℝ)) :=
        mul_le_mul_of_nonneg_left hl hp
    _ = _ := by ring

theorem pre_le {N D : ℕ} (hD : 1 ≤ D) :
    preBoundF N D ≤ (1 / (0.00367655 : ℝ) + 1) ^ 2 *
      ((N : ℝ) ^ 2 / (D : ℝ) ^ ((63 : ℝ) / 1000)) := by
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hpos : (0 : ℝ) < D := by linarith
  have hl := log_add_one_le hx (ε := 0.00367655) (by norm_num)
  have hl0 : 0 ≤ Real.log D + 1 := by have := Real.log_nonneg hx; linarith
  have hsq : (Real.log D + 1) ^ 2 ≤ ((1 / (0.00367655 : ℝ) + 1) * (D : ℝ) ^ (0.00367655 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hl0 hl 2
  have hr : (D : ℝ) ^ (0.0703531 : ℝ)
      = (D : ℝ) ^ ((63 : ℝ) / 1000) * ((D : ℝ) ^ (0.00367655 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]; norm_num
  have hA : 0 < (D : ℝ) ^ ((63 : ℝ) / 1000) := Real.rpow_pos_of_pos hpos _
  have hB : 0 < (D : ℝ) ^ (0.00367655 : ℝ) := Real.rpow_pos_of_pos hpos _
  unfold preBoundF
  rw [hr, div_le_iff₀ (by positivity)]
  have hN : 0 ≤ (N : ℝ) ^ 2 := by positivity
  calc (N : ℝ) ^ 2 * (Real.log D + 1) ^ 2
      ≤ (N : ℝ) ^ 2 * ((1 / (0.00367655 : ℝ) + 1) * (D : ℝ) ^ (0.00367655 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hN
    _ = _ := by field_simp

theorem timeBound_proof : Sol_BX_L7.TimeBound := by
  obtain ⟨C, hC⟩ := allInstancesTimeF_le cShared30
  set M : ℝ := max (1 / (0.0073529 : ℝ) + 1) ((1 / (0.00367655 : ℝ) + 1) ^ 2) with hM
  have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨max C 0 * M, fun N D w hD hN => ?_⟩
  have hreg : D ^ 1249 ≤ N ^ 71 := by
    calc D ^ 1249 ≤ D ^ 1278 := Nat.pow_le_pow_right hD (by norm_num)
      _ = (D ^ 18) ^ 71 := by rw [← pow_mul]
      _ ≤ N ^ 71 := Nat.pow_le_pow_left hN 71
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hpos : (0 : ℝ) < D := by linarith
  have hq0 : 0 ≤ queryBoundF D := by
    unfold queryBoundF
    have := Real.log_nonneg hx
    exact mul_nonneg (Real.rpow_nonneg hpos.le _) (by linarith)
  have hp0 : 0 ≤ preBoundF N D := by
    unfold preBoundF; positivity
  have hq : queryBoundF D ≤ M * (D : ℝ) ^ ((437 : ℝ) / 1000) :=
    (query_le hD).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hpos.le ((437 : ℝ) / 1000)))
  have hp : preBoundF N D ≤ M * ((N : ℝ) ^ 2 / (D : ℝ) ^ ((63 : ℝ) / 1000)) :=
    (pre_le (N := N) hD).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity))
  have key : ∀ w' ∈ Finset.range (w + 1),
      (allInstancesTimeF cShared30 [N, D, w', 1] : ℝ) ≤ max C 0 * M *
        ((N : ℝ) ^ 2 / (D : ℝ) ^ ((63 : ℝ) / 1000) + w * (D : ℝ) ^ ((437 : ℝ) / 1000)) := by
    intro w' hw'
    have hw : (w' : ℝ) ≤ w := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hw')
    have h1 := hC N D w' 1 hD hreg
    have hX : 0 ≤ (w' : ℝ) * queryBoundF D + preBoundF N D := by positivity
    have h2 : C * ((w' : ℝ) * queryBoundF D + preBoundF N D)
        ≤ max C 0 * ((w' : ℝ) * queryBoundF D + preBoundF N D) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hX
    have h3 : (w' : ℝ) * queryBoundF D + preBoundF N D
        ≤ M * ((N : ℝ) ^ 2 / (D : ℝ) ^ ((63 : ℝ) / 1000) + w * (D : ℝ) ^ ((437 : ℝ) / 1000)) := by
      have : (w' : ℝ) * queryBoundF D ≤ w * (M * (D : ℝ) ^ ((437 : ℝ) / 1000)) :=
        mul_le_mul hw hq hq0 (by positivity)
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (le_max_right C 0)
    calc (allInstancesTimeF cShared30 [N, D, w', 1] : ℝ) ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ _ := h4
      _ = _ := by ring
  have hT : ∃ w' ∈ Finset.range (w + 1), thinT N D w = allInstancesTimeF cShared30 [N, D, w', 1] :=
    Finset.exists_mem_eq_sup _ ⟨0, by simp⟩ _
  obtain ⟨w', hw', he⟩ := hT
  rw [he]
  exact key w' hw'

end Sol_BX_L7.A


/-! ===== BX_B1 ===== -/

/-! # (B1) the dedup/scatter procedure `dupBody` solves `dupThinTask`

Put every new helper lemma inside `namespace Sol_BX_L7.B1` (no `_root_`/absolute `Light.` names):
the final submission concatenates BX_Compiler, BX_Defs, BX_A, BX_B1, BX_B2 into one file.
-/

set_option autoImplicit false

namespace Sol_BX_L7.B1

open Light Light.Filter Light.Sec4 ThreeSumApsp

/-! ## Loop rules (copied from the accepted `allInstancesF_programF` source) -/

section rules
variable {lim : Limits} {P : Program} {d : ℕ}

theorem endsStore {σ T a e} {Q : State → Prop} (ha : a.Safe lim σ) (he : e.Safe lim σ)
    (hA : lim.Addr (a.val σ)) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }) :
    Ends lim P d (.store a e) σ T Q :=
  ⟨_, _, .store ha he hA, hT, h⟩

theorem endsWhileConst {σ c s T} {Q : State → Prop} (I : ℕ → State → Prop) (n b : ℕ)
    (hI : I 0 σ)
    (hs : ∀ i σ, i < n → I i σ → c.Safe lim σ ∧ c.Holds σ ∧ Ends lim P d s σ b (I (i + 1)))
    (hn : ∀ σ, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧ Q σ)
    (hT : n * (c.cost + 1 + b) + (c.cost + 1) ≤ T) : Ends lim P d (.while c s) σ T Q := by
  have aux : ∀ j i σ, i + j = n → I i σ →
      Ends lim P d (.while c s) σ (j * (c.cost + 1 + b) + (c.cost + 1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3⟩ := hn σ hi
      exact ⟨σ, _, .whileFalse h1 h2, by simp, h3⟩
    | succ j ih =>
      intro i σ hij hi
      obtain ⟨h1, h2, σ', k₁, he₁, hk₁, hi'⟩ := hs i σ (by omega) hi
      obtain ⟨σ'', k₂, he₂, hk₂, hq⟩ := ih (i + 1) σ' (by omega) hi'
      refine ⟨σ'', _, .whileTrue h1 h2 he₁ he₂, ?_, hq⟩
      rw [Nat.succ_mul]
      omega
  exact (aux n 0 σ (by omega) hI).mono hT fun _ h => h

/-- Counting loops (as `Ends.for` of the reference). -/
theorem endsFor {σ : State} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ} {Q : State → Prop}
    (I : ℕ → State → Prop) (n b : ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 })
    (round : ∀ (j : ℕ) (σ : State), j < n → σ.loc i = j → I j σ → Ends lim P d body σ b fun σ' =>
      σ'.loc i = j ∧ I (j + 1) { σ' with loc := Function.update σ'.loc i ((j : ℤ) + 1) })
    (done : ∀ σ : State, σ.loc i = n → I n σ → Q σ)
    (bound : ∀ (j : ℕ) (σ : State), j ≤ n → σ.loc i = j → I j σ → hi.Safe lim σ ∧ hi.val σ = n)
    (hn : (n : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word)
    (hT : n * (hi.cost + b + 7) + hi.cost + 5 ≤ T) :
    Ends lim P d (Stmt.for i hi body) σ T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := by omega
  refine Ends.seq 2 (n * (hi.cost + b + 7) + hi.cost + 3)
    (Ends.set (by simpa using h0) (by simp) ?_) (by omega)
  refine endsWhileConst (fun j σ => σ.loc i = j ∧ I j σ) n (b + 4) ⟨by simp, by simpa using start⟩
    ?_ ?_ (le_of_eq (by simp only [Cond.cost, Expr.cost]; ring))
  · rintro j σ hj ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound j σ hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, Ends.seq b 4 ((round j σ hj hc hI).mono le_rfl ?_) le_rfl⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · rintro σ' ⟨hc', hI'⟩
      have hval : (Expr.op Op.add (v i) (k 1)).val σ' = (j : ℤ) + 1 := by simp [hc']
      have hj' : (j : ℤ) + 1 ≤ n := by exact_mod_cast hj
      refine Ends.set ⟨trivial, ?_, ?_⟩ (by simp) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(Expr.op Op.add (v i) (k 1)).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact hI'
  · rintro σ ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound n σ le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, done σ hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _

end rules

/-! ## Deduplication of a list of positions -/

/-- The distinct members of a list, in the order of their first occurrence. -/
def dd (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.foldl (fun acc q => if q ∈ acc then acc else acc ++ [q]) []

theorem dd_nil : dd [] = [] := rfl

theorem dd_snoc (l : List (ℕ × ℕ)) (q : ℕ × ℕ) :
    dd (l ++ [q]) = if q ∈ dd l then dd l else dd l ++ [q] := by
  unfold dd
  rw [List.foldl_append]
  rfl

theorem mem_dd (l : List (ℕ × ℕ)) (q : ℕ × ℕ) : q ∈ dd l ↔ q ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [dd_nil]
  | append_singleton l a ih =>
    rw [dd_snoc]
    split_ifs with h
    · rw [ih]; simp only [List.mem_append, List.mem_singleton]
      constructor
      · exact Or.inl
      · rintro (h' | rfl)
        · exact h'
        · exact ih.1 h
    · simp [ih]

theorem nodup_dd (l : List (ℕ × ℕ)) : (dd l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp [dd_nil]
  | append_singleton l a ih =>
    rw [dd_snoc]
    split_ifs with h
    · exact ih
    · rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton a, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      rintro rfl
      exact h (hy ▸ hx)

theorem length_dd_le (l : List (ℕ × ℕ)) : (dd l).length ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [dd_nil]
  | append_singleton l a ih =>
    rw [dd_snoc]
    split_ifs <;> simp <;> omega

/-- The table entry of the position `(i, j)`: its index in `S` plus one, or 0. -/
def tab (S : List (ℕ × ℕ)) (i j : ℕ) : ℤ :=
  if (i, j) ∈ S then ((S.idxOf (i, j) + 1 : ℕ) : ℤ) else 0

theorem tab_nil (i j : ℕ) : tab [] i j = 0 := by simp [tab]

theorem tab_snoc_self {S : List (ℕ × ℕ)} {q : ℕ × ℕ} (hq : q ∉ S) :
    tab (S ++ [q]) q.1 q.2 = ((S.length + 1 : ℕ) : ℤ) := by
  unfold tab
  rw [if_pos (by simp)]
  rw [List.idxOf_append_of_notMem hq]
  simp

theorem tab_snoc_ne {S : List (ℕ × ℕ)} {q : ℕ × ℕ} (i j : ℕ) (hne : (i, j) ≠ q) :
    tab (S ++ [q]) i j = tab S i j := by
  unfold tab
  by_cases h : (i, j) ∈ S
  · rw [if_pos (by simp [h]), if_pos h, List.idxOf_append_of_mem h]
  · rw [if_neg (by simp [h, hne]), if_neg h]

theorem tab_mem {S : List (ℕ × ℕ)} {q : ℕ × ℕ} (hq : q ∈ S) :
    tab S q.1 q.2 = ((S.idxOf q + 1 : ℕ) : ℤ) := by
  unfold tab
  rw [if_pos hq]

theorem tab_eq_zero {S : List (ℕ × ℕ)} {q : ℕ × ℕ} : tab S q.1 q.2 = 0 ↔ q ∉ S := by
  unfold tab
  by_cases h : q ∈ S
  · rw [if_pos h]; simp only [h, not_true_eq_false, iff_false]; omega
  · rw [if_neg h]; simp [h]

/-! ## Small helpers -/

theorem tn2 (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega

theorem pos_inj {N i j i' j' : ℕ} (hj : j < N) (hj' : j' < N) (h : i * N + j = i' * N + j') :
    i = i' ∧ j = j' := by
  have hN : 0 < N := by omega
  have h1 : (i * N + j) / N = i := by
    rw [add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hj, zero_add]
  have h2 : (i' * N + j') / N = i' := by
    rw [add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hj', zero_add]
  have h3 : (i * N + j) % N = j := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h4 : (i' * N + j') % N = j' := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
  constructor
  · rw [← h1, ← h2, h]
  · rw [← h3, ← h4, h]

theorem idx_lt {N i j : ℕ} (hi : i < N) (hj : j < N) : i * N + j < N * N := by nlinarith

section rules2
variable {lim : Limits} {P : Program} {d : ℕ}

theorem setV {σ : State} {T x e} {Q : State → Prop} (z : ℤ) (hz : e.val σ = z)
    (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T) (h : Q ⟨Function.update σ.loc x z, σ.mem⟩) :
    Ends lim P d (.set x e) σ T Q :=
  Ends.set hs hT (by rw [hz]; exact h)

theorem storeV {σ : State} {T a e} {Q : State → Prop} (b : ℕ) (z : ℤ) (hb : a.val σ = (b : ℤ))
    (hz : e.val σ = z) (ha : a.Safe lim σ) (he : e.Safe lim σ) (hsp : b < lim.space)
    (hT : a.cost + e.cost + 1 ≤ T) (h : Q ⟨σ.loc, Function.update σ.mem b z⟩) :
    Ends lim P d (.store a e) σ T Q :=
  endsStore ha he ⟨by rw [hb]; omega, by rw [hb]; exact_mod_cast hsp⟩ hT
    (by rw [hb, hz, Int.toNat_natCast]; exact h)

end rules2

/-! ## The state of `dupBody` -/

/-- The fixed local variables of `dupBody`. -/
structure Lo (x : ThinInst) (fr : ℕ) (L : ℕ → ℤ) : Prop where
  l0 : L 0 = x.N
  l1 : L 1 = x.D
  l2 : L 2 = x.w
  l3 : L 3 = x.U
  l4 : L 4 = x.x
  l5 : L 5 = x.y
  l6 : L 6 = x.wi
  l7 : L 7 = x.wj
  l8 : L 8 = x.out
  l9 : L 9 = fr
  l13 : L 13 = ((fr + x.N * x.N : ℕ) : ℤ)
  l14 : L 14 = ((fr + x.N * x.N + x.w : ℕ) : ℤ)
  l15 : L 15 = ((fr + x.N * x.N + 2 * x.w : ℕ) : ℤ)
  l16 : L 16 = ((fr + x.N * x.N + 3 * x.w : ℕ) : ℤ)

theorem Lo.upd {x : ThinInst} {fr : ℕ} {L : ℕ → ℤ} (h : Lo x fr L) (i : ℕ)
    (hi : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 17) (z : ℤ) : Lo x fr (Function.update L i z) := by
  have e : ∀ j, j ≠ i → Function.update L i z j = L j := fun j hj => Function.update_of_ne hj _ _
  exact ⟨by rw [e 0 (by omega)]; exact h.l0, by rw [e 1 (by omega)]; exact h.l1,
    by rw [e 2 (by omega)]; exact h.l2, by rw [e 3 (by omega)]; exact h.l3,
    by rw [e 4 (by omega)]; exact h.l4, by rw [e 5 (by omega)]; exact h.l5,
    by rw [e 6 (by omega)]; exact h.l6, by rw [e 7 (by omega)]; exact h.l7,
    by rw [e 8 (by omega)]; exact h.l8, by rw [e 9 (by omega)]; exact h.l9,
    by rw [e 13 (by omega)]; exact h.l13, by rw [e 14 (by omega)]; exact h.l14,
    by rw [e 15 (by omega)]; exact h.l15, by rw [e 16 (by omega)]; exact h.l16⟩

/-- The positions. -/
def Qp (x : ThinInst) : List (ℕ × ℕ) := x.WI.zip x.WJ

/-- The distinct positions among the first `j`. -/
def Sj (x : ThinInst) (j : ℕ) : List (ℕ × ℕ) := dd ((Qp x).take j)

/-- All distinct positions. -/
def SF (x : ThinInst) : List (ℕ × ℕ) := dd (Qp x)

/-- The memory during the dedup loop, before round `j`. -/
structure DInv (x : ThinInst) (fr : ℕ) (μ0 : ℕ → ℤ) (S : List (ℕ × ℕ)) (μ : ℕ → ℤ) : Prop where
  keep : ∀ b < fr, μ b = μ0 b
  tabv : ∀ i < x.N, ∀ jj < x.N, μ (fr + (i * x.N + jj)) = tab S i jj
  s1 : ∀ i (h : i < S.length), μ (fr + x.N * x.N + i) = (S[i].1 : ℤ)
  s2 : ∀ i (h : i < S.length), μ (fr + x.N * x.N + x.w + i) = (S[i].2 : ℤ)

theorem Qp_length {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : DupPre x μ fr) :
    (Qp x).length = x.w := by
  simp [Qp, hpre.lenWI, hpre.lenWJ]

theorem Qp_lt {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : DupPre x μ fr) {q : ℕ × ℕ}
    (hq : q ∈ Qp x) : q.1 < x.N ∧ q.2 < x.N :=
  ⟨hpre.ltWI _ (List.of_mem_zip hq).1, hpre.ltWJ _ (List.of_mem_zip hq).2⟩

theorem Sj_lt {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : DupPre x μ fr) {j : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ Sj x j) : q.1 < x.N ∧ q.2 < x.N :=
  Qp_lt hpre (List.mem_of_mem_take ((mem_dd _ _).1 hq))

theorem Sj_length_le (x : ThinInst) (j : ℕ) : (Sj x j).length ≤ j :=
  (length_dd_le _).trans (List.length_take_le _ _)

theorem Sj_succ {x : ThinInst} {j : ℕ} (hj : j < (Qp x).length) :
    Sj x (j + 1) = if (Qp x)[j] ∈ Sj x j then Sj x j else Sj x j ++ [(Qp x)[j]] := by
  unfold Sj
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, dd_snoc]

theorem DInv.new {x : ThinInst} {fr : ℕ} {μ0 μ : ℕ → ℤ} {S : List (ℕ × ℕ)} (h : DInv x fr μ0 S μ)
    {q : ℕ × ℕ} (hq : q ∉ S) (hlt : q.1 < x.N ∧ q.2 < x.N) (hSw : S.length < x.w) :
    DInv x fr μ0 (S ++ [q])
      (Function.update (Function.update (Function.update μ (fr + x.N * x.N + S.length) q.1)
        (fr + x.N * x.N + x.w + S.length) q.2) (fr + (q.1 * x.N + q.2))
        ((S.length + 1 : ℕ) : ℤ)) := by
  have hP := idx_lt hlt.1 hlt.2
  refine ⟨fun b hb => ?_, fun i hi jj hjj => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact h.keep b hb
  · have hP' := idx_lt hi hjj
    by_cases hij : (i, jj) = q
    · subst hij
      rw [Function.update_self, tab_snoc_self hq]
    · have hne : fr + (i * x.N + jj) ≠ fr + (q.1 * x.N + q.2) := by
        intro he
        have := pos_inj hjj hlt.2 (by omega : i * x.N + jj = q.1 * x.N + q.2)
        exact hij (Prod.ext this.1 this.2)
      rw [Function.update_of_ne hne, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), tab_snoc_ne i jj hij]
      exact h.tabv i hi jj hjj
  · simp only [List.length_append, List.length_singleton] at hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rcases Nat.lt_or_ge i S.length with hi' | hi'
    · rw [Function.update_of_ne (by omega), h.s1 i hi', List.getElem_append_left hi']
    · obtain rfl : i = S.length := by omega
      rw [Function.update_self, List.getElem_append_right (by omega)]
      simp
  · simp only [List.length_append, List.length_singleton] at hi
    rw [Function.update_of_ne (by omega)]
    rcases Nat.lt_or_ge i S.length with hi' | hi'
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h.s2 i hi',
        List.getElem_append_left hi']
    · obtain rfl : i = S.length := by omega
      rw [Function.update_self, List.getElem_append_right (by omega)]
      simp

/-! ## The dedup loop -/

/-- The body of the dedup loop. -/
def body1 : Stmt :=
  .seq (.set 12 (.op .add (.op .add (v 9) (.op .mul (M (.op .add (v 6) (v 10))) (v 0)))
                      (M (.op .add (v 7) (v 10)))))
      (.ite (.eq (M (v 12)) (k 0))
        (.seq (.store (.op .add (v 13) (v 11)) (M (.op .add (v 6) (v 10)))) <|
         .seq (.store (.op .add (v 14) (v 11)) (M (.op .add (v 7) (v 10)))) <|
         .seq (.set 11 (.op .add (v 11) (k 1)))
              (.store (v 12) (v 11)))
        .skip)

theorem Qp_get {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : DupPre x μ fr) {j : ℕ}
    (hj : j < (Qp x).length) :
    μ (x.wi + j) = ((Qp x)[j].1 : ℤ) ∧ μ (x.wj + j) = ((Qp x)[j].2 : ℤ) := by
  have hlen := Qp_length hpre
  have h1 := hpre.segWI j (by simp [hpre.lenWI]; omega)
  have h2 := hpre.segWJ j (by simp [hpre.lenWJ]; omega)
  simp only [List.getElem_map] at h1 h2
  rw [h1, h2]
  simp [Qp]

theorem round1 {lim : Limits} {P : Program} {d : ℕ} {x : ThinInst} {fr : ℕ} {μ0 : ℕ → ℤ}
    (hpre : DupPre x μ0 fr) (hsp : fr + x.N * x.N + 3 * x.w + 4 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) {j : ℕ} (hj : j < x.w) (L : ℕ → ℤ) (μ : ℕ → ℤ)
    (hL : Lo x fr L) (h10 : L 10 = j) (h11 : L 11 = (Sj x j).length)
    (hM : DInv x fr μ0 (Sj x j) μ) :
    Ends lim P d body1 ⟨L, μ⟩ 60 fun σ' => σ'.loc 10 = j ∧ Lo x fr σ'.loc ∧
      σ'.loc 11 = (Sj x (j + 1)).length ∧ DInv x fr μ0 (Sj x (j + 1)) σ'.mem := by
  have hlen := Qp_length hpre
  have hjq : j < (Qp x).length := by omega
  have hg := Qp_get hpre hjq
  have hI : μ (x.wi + j) = ((Qp x)[j].1 : ℤ) := by
    rw [hM.keep _ (by have := hpre.belowWI; omega)]; exact hg.1
  have hJ : μ (x.wj + j) = ((Qp x)[j].2 : ℤ) := by
    rw [hM.keep _ (by have := hpre.belowWJ; omega)]; exact hg.2
  have hSucc := Sj_succ hjq
  have hlt := Qp_lt hpre (List.getElem_mem hjq)
  generalize (Qp x)[j] = q at hI hJ hSucc hlt
  have hSl := Sj_length_le x j
  have hP := idx_lt hlt.1 hlt.2
  have hPz : (q.1 : ℤ) * x.N + q.2 < (x.N : ℤ) * x.N := by exact_mod_cast hP
  have hNN : (0 : ℤ) ≤ (q.1 : ℤ) * x.N := by positivity
  have hSp : (fr : ℤ) + x.N * x.N + 3 * x.w + 4 ≤ lim.space := by exact_mod_cast hsp
  have hbWI := hpre.belowWI
  have hbWJ := hpre.belowWJ
  have hT12 : μ (fr + (q.1 * x.N + q.2)) = tab (Sj x j) q.1 q.2 := hM.tabv _ hlt.1 _ hlt.2
  refine Ends.seq 14 46 (setV ((fr + (q.1 * x.N + q.2) : ℕ) : ℤ) ?_ ?_ (by simp) ?_) (by norm_num)
  · simp only [Expr.val, Op.eval, hL.l6, hL.l7, hL.l9, hL.l0, h10, tn2, hI, hJ]; push_cast; ring
  · simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, hL.l6, hL.l7, hL.l9, hL.l0, h10, tn2,
      hI, hJ, abs_le, true_and]
    omega
  simp only
  refine Ends.ite 41 ?_ ?_ ?_ (by simp)
  · simp only [Cond.Safe, Expr.Safe, Expr.val, Limits.Addr, Function.update_self]
    refine ⟨⟨trivial, by omega, by push_cast; omega⟩, by simp; omega⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, Function.update_self, Int.toNat_natCast, hT12,
      Nat.cast_zero] at hc
    have hqS : q ∉ Sj x j := tab_eq_zero.1 hc
    rw [if_neg hqS] at hSucc
    have hSw : (Sj x j).length < x.w := by omega
    refine Ends.seq 8 33 (storeV (fr + x.N * x.N + (Sj x j).length) (q.1 : ℤ) ?_ ?_ ?_ ?_ ?_
      (by simp) ?_) (by norm_num)
    · simp [Function.update_apply, hL.l13, h11]
    · simp [Function.update_apply, hL.l6, h10, tn2, hI]
    · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, hL.l13, h11]
      simp only [abs_le, true_and]; push_cast; omega
    · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, hL.l6, h10, Limits.Addr]
      simp only [abs_le, true_and]; push_cast; omega
    · omega
    simp only
    refine Ends.seq 8 25 (storeV (fr + x.N * x.N + x.w + (Sj x j).length) (q.2 : ℤ) ?_ ?_ ?_ ?_ ?_
      (by simp) ?_) (by norm_num)
    · simp [Function.update_apply, hL.l14, h11]
    · have : x.wj + j ≠ fr + x.N * x.N + (Sj x j).length := by omega
      simp [Function.update_apply, hL.l7, h10, tn2, hJ, this]
    · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, hL.l14, h11]
      simp only [abs_le, true_and]; push_cast; omega
    · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, hL.l7, h10, Limits.Addr]
      simp only [abs_le, true_and]; push_cast; omega
    · omega
    simp only
    refine Ends.seq 4 21 (setV (((Sj x j).length + 1 : ℕ) : ℤ) ?_ ?_ (by simp) ?_) (by norm_num)
    · simp [Function.update_apply, h11]
    · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, h11]
      simp only [abs_le, true_and]; push_cast; omega
    simp only
    refine storeV (fr + (q.1 * x.N + q.2)) (((Sj x j).length + 1 : ℕ) : ℤ) ?_ ?_ ?_ ?_ ?_
      (by simp) ?_
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp only [Expr.Safe]
    · simp only [Expr.Safe]
    · omega
    simp only
    refine ⟨by simp [Function.update_apply, h10], ((hL.upd 12 (by omega) _).upd 11 (by omega) _),
      by simp [hSucc], ?_⟩
    rw [hSucc]
    exact hM.new hqS hlt hSw
  · intro hc
    simp only [Cond.Holds, Expr.val, Function.update_self, Int.toNat_natCast, hT12,
      Nat.cast_zero] at hc
    have hqS : q ∈ Sj x j := by
      by_contra h
      exact hc (tab_eq_zero.2 h)
    rw [if_pos hqS] at hSucc
    refine Ends.skip ⟨by simp [Function.update_apply, h10], hL.upd 12 (by omega) _,
      by simp [Function.update_apply, h11, hSucc], ?_⟩
    rw [hSucc]; exact hM

theorem Sj_zero (x : ThinInst) : Sj x 0 = [] := by simp [Sj, dd_nil]

theorem Sj_full {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : DupPre x μ fr) : Sj x x.w = SF x := by
  unfold Sj SF
  rw [List.take_of_length_le (by rw [Qp_length hpre])]

theorem loop1 {lim : Limits} {P : Program} {d : ℕ} {x : ThinInst} {fr : ℕ} {μ0 : ℕ → ℤ}
    (hpre : DupPre x μ0 fr) (hsp : fr + x.N * x.N + 3 * x.w + 4 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (L : ℕ → ℤ) (hL : Lo x fr L) (h11 : L 11 = 0) :
    Ends lim P d (Stmt.for 10 (v 2) body1) ⟨L, μ0⟩ (x.w * 68 + 6)
      (fun σ' => Lo x fr σ'.loc ∧ σ'.loc 11 = (SF x).length ∧ DInv x fr μ0 (SF x) σ'.mem) := by
  have hSp : (fr : ℤ) + x.N * x.N + 3 * x.w + 4 ≤ lim.space := by exact_mod_cast hsp
  have hNN : (0 : ℤ) ≤ (x.N : ℤ) * x.N := by positivity
  refine endsFor (fun j σ => Lo x fr σ.loc ∧ σ.loc 11 = (Sj x j).length ∧
      DInv x fr μ0 (Sj x j) σ.mem) x.w 60 ?_ ?_ ?_ ?_ (by omega) (by omega) (by simp)
  · refine ⟨hL.upd 10 (by omega) _, by simp [Sj_zero, h11], ?_⟩
    rw [Sj_zero]
    refine ⟨fun b _ => rfl, fun i hi jj hjj => ?_, fun i h => by simp at h, fun i h => by simp at h⟩
    rw [tab_nil]
    exact hpre.zero _ (idx_lt hi hjj)
  · rintro j ⟨L, μ⟩ hj h10 ⟨hL, h11, hM⟩
    refine (round1 hpre hsp hsw hj L μ hL h10 h11 hM).mono le_rfl ?_
    rintro ⟨L', μ'⟩ ⟨a, b, c, e⟩
    refine ⟨a, b.upd 10 (by omega) _, ?_, e⟩
    simp only [Function.update_of_ne (show (11 : ℕ) ≠ 10 by omega)]
    exact c
  · rintro ⟨L, μ⟩ - ⟨hL, h11, hM⟩
    rw [Sj_full hpre] at h11 hM
    exact ⟨hL, h11, hM⟩
  · rintro j ⟨L, μ⟩ - - ⟨hL, -, -⟩
    exact ⟨trivial, by simp; exact hL.l2⟩

/-! ## The scatter loop -/

/-- The body of the scatter loop. -/
def body2 : Stmt :=
  .seq (.set 12 (.op .add (.op .add (v 9) (.op .mul (M (.op .add (v 6) (v 10))) (v 0)))
                        (M (.op .add (v 7) (v 10)))))
        (.store (.op .add (v 8) (v 10)) (M (.op .sub (.op .add (v 15) (M (v 12))) (k 1))))

/-- The wanted entry at a position. -/
def entQ (x : ThinInst) (q : ℕ × ℕ) : ℤ := thinEntry x.N x.D x.X x.Y q.1 q.2

/-- The memory after the call of `allInstancesF`. -/
structure Mid (x : ThinInst) (fr : ℕ) (μ : ℕ → ℤ) : Prop where
  g1 : ∀ a (h : a < (Qp x).length), μ (x.wi + a) = ((Qp x)[a].1 : ℤ) ∧
    μ (x.wj + a) = ((Qp x)[a].2 : ℤ)
  g2 : ∀ q ∈ Qp x, μ (fr + (q.1 * x.N + q.2)) = (((SF x).idxOf q + 1 : ℕ) : ℤ)
  g3 : ∀ i (h : i < (SF x).length), μ (fr + x.N * x.N + 2 * x.w + i) = entQ x (SF x)[i]

theorem tn3 (a b : ℕ) : ((a : ℤ) + ((b + 1 : ℕ) : ℤ) - 1).toNat = a + b := by omega

theorem round2 {lim : Limits} {P : Program} {d : ℕ} {x : ThinInst} {fr : ℕ} {μ0 μ2 : ℕ → ℤ}
    (hpre : DupPre x μ0 fr) (hsp : fr + x.N * x.N + 3 * x.w + 4 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hmid : Mid x fr μ2) {j : ℕ} (hj : j < x.w)
    (L : ℕ → ℤ) (μ : ℕ → ℤ) (hL : Lo x fr L) (h10 : L 10 = j)
    (hout : ∀ b, (b < x.out ∨ x.out + x.w ≤ b) → μ b = μ2 b)
    (hdone : ∀ a (h : a < j) (h' : a < (Qp x).length), μ (x.out + a) = entQ x ((Qp x)[a])) :
    Ends lim P d body2 ⟨L, μ⟩ 30 fun σ' => σ'.loc 10 = j ∧ Lo x fr σ'.loc ∧
      (∀ b, (b < x.out ∨ x.out + x.w ≤ b) → σ'.mem b = μ2 b) ∧
      (∀ a (h : a < j + 1) (h' : a < (Qp x).length),
        σ'.mem (x.out + a) = entQ x ((Qp x)[a])) := by
  have hlen := Qp_length hpre
  have hjq : j < (Qp x).length := by omega
  have hapWI := hpre.apartWI
  have hapWJ := hpre.apartWJ
  have hbO := hpre.belowOut
  have hbWI := hpre.belowWI
  have hbWJ := hpre.belowWJ
  have hI : μ (x.wi + j) = ((Qp x)[j].1 : ℤ) := by
    rw [hout _ (by omega)]; exact (hmid.g1 j hjq).1
  have hJ : μ (x.wj + j) = ((Qp x)[j].2 : ℤ) := by
    rw [hout _ (by omega)]; exact (hmid.g1 j hjq).2
  have hqmem : (Qp x)[j] ∈ Qp x := List.getElem_mem hjq
  have hlt := Qp_lt hpre hqmem
  have hqS : (Qp x)[j] ∈ SF x := (mem_dd _ _).2 hqmem
  have hidx : (SF x).idxOf (Qp x)[j] < (SF x).length := List.idxOf_lt_length_of_mem hqS
  have hent : entQ x (SF x)[(SF x).idxOf (Qp x)[j]] = entQ x (Qp x)[j] := by
    rw [List.getElem_idxOf]
  have hSFl : (SF x).length ≤ x.w := by
    have := length_dd_le (Qp x); unfold SF; omega
  have hP := idx_lt hlt.1 hlt.2
  have hT : μ (fr + ((Qp x)[j].1 * x.N + (Qp x)[j].2)) =
      (((SF x).idxOf (Qp x)[j] + 1 : ℕ) : ℤ) := by
    rw [hout _ (by omega)]; exact hmid.g2 _ hqmem
  have hO : μ (fr + x.N * x.N + 2 * x.w + (SF x).idxOf (Qp x)[j]) = entQ x (Qp x)[j] := by
    rw [hout _ (by omega), hmid.g3 _ hidx, hent]
  have hdone' : ∀ a (h : a < j) (h' : a < (Qp x).length), μ (x.out + a) = entQ x ((Qp x)[a]) :=
    hdone
  clear hdone
  generalize hqdef : (Qp x)[j] = q at hI hJ hlt hT hO hP hidx hqS
  generalize (SF x).idxOf q = idx at hT hO hidx
  have hPz : (q.1 : ℤ) * x.N + q.2 < (x.N : ℤ) * x.N := by exact_mod_cast hP
  have hNN : (0 : ℤ) ≤ (q.1 : ℤ) * x.N := by positivity
  have hSp : (fr : ℤ) + x.N * x.N + 3 * x.w + 4 ≤ lim.space := by exact_mod_cast hsp
  refine Ends.seq 14 16 (setV ((fr + (q.1 * x.N + q.2) : ℕ) : ℤ) ?_ ?_ (by simp) ?_) (by norm_num)
  · simp only [Expr.val, Op.eval, hL.l6, hL.l7, hL.l9, hL.l0, h10, tn2, hI, hJ]; push_cast; ring
  · simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, hL.l6, hL.l7, hL.l9, hL.l0, h10, tn2,
      hI, hJ, abs_le, true_and]
    omega
  simp only
  refine storeV (x.out + j) (entQ x q) ?_ ?_ ?_ ?_ ?_ (by simp) ?_
  · simp [hL.l8, h10]
  · simp only [Expr.val, Op.eval, Function.update_self, Function.update_of_ne
      (show (15 : ℕ) ≠ 12 by omega), hL.l15, Int.toNat_natCast, hT]
    rw [← hO]; congr 1; omega
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_of_ne (show (8 : ℕ) ≠ 12 by omega),
      Function.update_of_ne (show (10 : ℕ) ≠ 12 by omega), hL.l8, h10, abs_le, true_and]
    omega
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_self, Function.update_of_ne
      (show (15 : ℕ) ≠ 12 by omega), hL.l15, Int.toNat_natCast, hT, Limits.Addr, abs_le, true_and]
    push_cast
    omega
  · omega
  simp only
  refine ⟨by simp [h10], hL.upd 12 (by omega) _, fun b hb => ?_, fun a ha ha' => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact hout b hb
  · rcases Nat.lt_or_ge a j with h | h
    · rw [Function.update_of_ne (by omega)]; exact hdone' a h ha'
    · obtain rfl : a = j := by omega
      rw [Function.update_self, ← hqdef]

theorem loop2 {lim : Limits} {P : Program} {d : ℕ} {x : ThinInst} {fr : ℕ} {μ0 μ2 : ℕ → ℤ}
    (hpre : DupPre x μ0 fr) (hsp : fr + x.N * x.N + 3 * x.w + 4 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hmid : Mid x fr μ2) (L : ℕ → ℤ) (hL : Lo x fr L) :
    Ends lim P d (Stmt.for 10 (v 2) body2) ⟨L, μ2⟩ (x.w * 38 + 6)
      (fun σ' => Seg σ'.mem x.out (thinOut x.N x.D x.X x.Y x.WI x.WJ) ∧
        ∀ b, (b < x.out ∨ x.out + x.w ≤ b) → σ'.mem b = μ2 b) := by
  have hSp : (fr : ℤ) + x.N * x.N + 3 * x.w + 4 ≤ lim.space := by exact_mod_cast hsp
  have hNN : (0 : ℤ) ≤ (x.N : ℤ) * x.N := by positivity
  refine endsFor (fun j σ => Lo x fr σ.loc ∧
      (∀ b, (b < x.out ∨ x.out + x.w ≤ b) → σ.mem b = μ2 b) ∧
      (∀ a (h : a < j) (h' : a < (Qp x).length), σ.mem (x.out + a) = entQ x ((Qp x)[a])))
      x.w 30 ?_ ?_ ?_ ?_ (by omega) (by omega) (by simp)
  · exact ⟨hL.upd 10 (by omega) _, fun b _ => rfl, fun a h => absurd h (Nat.not_lt_zero _)⟩
  · rintro j ⟨L, μ⟩ hj h10 ⟨hL, hout, hdone⟩
    refine (round2 hpre hsp hsw hmid hj L μ hL h10 hout hdone).mono le_rfl ?_
    rintro ⟨L', μ'⟩ ⟨a, b, c, e⟩
    exact ⟨a, b.upd 10 (by omega) _, c, e⟩
  · rintro ⟨L, μ⟩ - ⟨hL, hout, hdone⟩
    refine ⟨?_, hout⟩
    show Seg μ x.out ((Qp x).map (entQ x))
    intro i hi
    rw [List.length_map] at hi
    rw [List.getElem_map]
    exact hdone i (by rw [Qp_length hpre] at hi; exact hi) hi
  · rintro j ⟨L, μ⟩ - - ⟨hL, -, -⟩
    exact ⟨trivial, by simp; exact hL.l2⟩

/-! ## The call of `allInstancesF` -/

theorem zip_map_fst_snd (l : List (ℕ × ℕ)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem SF_length_le {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : DupPre x μ fr) :
    (SF x).length ≤ x.w := by
  have := length_dd_le (Qp x); rw [Qp_length hpre] at this; exact this

/-- The instance handed to `allInstancesF`: the distinct positions. -/
def innerInst (x : ThinInst) (fr : ℕ) : ThinInst where
  N := x.N
  D := x.D
  w := (SF x).length
  U := x.U
  x := x.x
  y := x.y
  wi := fr + x.N * x.N
  wj := fr + x.N * x.N + x.w
  out := fr + x.N * x.N + 2 * x.w
  X := x.X
  Y := x.Y
  WI := (SF x).map Prod.fst
  WJ := (SF x).map Prod.snd

theorem pre_inner {x : ThinInst} {fr : ℕ} {μ0 μ1 : ℕ → ℤ} (hpre : DupPre x μ0 fr)
    (hM : DInv x fr μ0 (SF x) μ1) :
    ThinInst.Pre (innerInst x fr) μ1 (fr + x.N * x.N + 3 * x.w) := by
  have hSF := SF_length_le hpre
  have hbX := hpre.belowX
  have hbY := hpre.belowY
  have hsegX : Seg μ1 x.x x.X := fun i hi => by
    rw [hM.keep _ (by rw [hpre.lenX] at hi; omega)]; exact hpre.segX i hi
  have hsegY : Seg μ1 x.y x.Y := fun i hi => by
    rw [hM.keep _ (by rw [hpre.lenY] at hi; omega)]; exact hpre.segY i hi
  have hmem : ∀ q ∈ SF x, q.1 < x.N ∧ q.2 < x.N := fun q hq =>
    Qp_lt hpre ((mem_dd _ _).1 hq)
  refine ⟨hpre.N_pos, hpre.D_pos, hpre.U_pos, hpre.lenX, hpre.lenY, by simp [innerInst],
    by simp [innerInst], hsegX, hsegY, ?_, ?_, hpre.leX, hpre.leY, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [innerInst, List.length_map] at hi ⊢
    simp only [List.getElem_map]
    exact hM.s1 i hi
  · intro i hi
    simp only [innerInst, List.length_map] at hi ⊢
    simp only [List.getElem_map]
    exact hM.s2 i hi
  · intro i hi
    simp only [innerInst, List.mem_map] at hi ⊢
    obtain ⟨q, hq, rfl⟩ := hi
    exact (hmem q hq).1
  · intro i hi
    simp only [innerInst, List.mem_map] at hi ⊢
    obtain ⟨q, hq, rfl⟩ := hi
    exact (hmem q hq).2
  · simp only [innerInst, zip_map_fst_snd]; exact nodup_dd _
  all_goals simp only [innerInst, Apart]; omega

theorem mid_of {x : ThinInst} {fr : ℕ} {μ0 μ1 μ2 : ℕ → ℤ} (hpre : DupPre x μ0 fr)
    (hM : DInv x fr μ0 (SF x) μ1)
    (hpost : thinTask.Post (innerInst x fr) μ1 (fr + x.N * x.N + 3 * x.w) 0 μ2) :
    Mid x fr μ2 := by
  obtain ⟨hseg, hkept⟩ := hpost
  simp only [thinTask, innerInst] at hseg hkept
  have hSF := SF_length_le hpre
  have hk : ∀ b, b < fr + x.N * x.N → μ2 b = μ1 b := fun b hb => hkept b ⟨by omega, by omega⟩
  refine ⟨fun a ha => ?_, fun q hq => ?_, fun i hi => ?_⟩
  · have hbWI := hpre.belowWI
    have hbWJ := hpre.belowWJ
    rw [Qp_length hpre] at ha
    rw [hk _ (by omega), hk _ (by omega), hM.keep _ (by omega), hM.keep _ (by omega)]
    exact Qp_get hpre (by rw [Qp_length hpre]; exact ha)
  · have hlt := Qp_lt hpre hq
    have hP := idx_lt hlt.1 hlt.2
    rw [hk _ (by omega), hM.tabv _ hlt.1 _ hlt.2, tab_mem (show q ∈ SF x from (mem_dd _ _).2 hq)]
  · have := hseg i (by simp [thinOut, zip_map_fst_snd]; exact hi)
    rw [this]
    simp only [thinOut, zip_map_fst_snd, List.getElem_map]
    rfl

/-- The final post-condition of `dupBody`. -/
def FinalPost (x : ThinInst) (μ0 : ℕ → ℤ) (fr : ℕ) (σ : State) : Prop :=
  Seg σ.mem x.out (thinOut x.N x.D x.X x.Y x.WI x.WJ) ∧ KeptBut μ0 σ.mem fr x.out x.w

theorem tail {R : Program} {lim : Limits} {d : ℕ} {x : ThinInst} {fr : ℕ} {μ0 : ℕ → ℤ}
    (hpre : DupPre x μ0 fr) (hsp : fr + x.N * x.N + 3 * x.w + 4 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hok : (allInstancesNeedF [x.N, x.D, x.w, x.U]).Ok lim (fr + x.N * x.N + 3 * x.w) (d + 1))
    (L : ℕ → ℤ) (μ1 : ℕ → ℤ) (hL : Lo x fr L) (h11 : L 11 = (SF x).length)
    (hM : DInv x fr μ0 (SF x) μ1) :
    Ends lim ((programF ++ [dupBody]) ++ R) d
      (.seq (.call Proc.allInstancesF [v 0, v 1, v 11, v 3, v 4, v 5, v 13, v 14, v 15, v 16] 17)
        (Stmt.for 10 (v 2) body2)) ⟨L, μ1⟩
      (12 + allInstancesTimeF cShared30 [x.N, x.D, (SF x).length, x.U] + (x.w * 38 + 6))
      (FinalPost x μ0 fr) := by
  obtain ⟨body, hb, H⟩ := Light.Filter.allInstancesF_programF
  have hpre' := pre_inner hpre hM
  have hok' : (allInstancesNeedF (thinTask.pars (innerInst x fr))).Ok lim
      (fr + x.N * x.N + 3 * x.w) (d + 1) := hok
  have H' := H ([dupBody] ++ R) lim (d + 1) (innerInst x fr) μ1 _ hpre' hok'
  rw [← List.append_assoc] at H'
  have hd : d < lim.depth := by
    have := hok.depth; simp only [allInstancesNeedF] at this; omega
  refine Ends.seq _ _ (Ends.call (allInstancesTimeF cShared30 [x.N, x.D, (SF x).length, x.U])
    (by simp) (getElem?_append_of_eq_some (getElem?_append_of_eq_some hb _) _) hd ?_
    (by simp)) le_rfl
  have hargs : ([v 0, v 1, v 11, v 3, v 4, v 5, v 13, v 14, v 15, v 16] : List Expr).map
      (·.val ⟨L, μ1⟩) = thinTask.args (innerInst x fr) ++ [((fr + x.N * x.N + 3 * x.w : ℕ) : ℤ)] := by
    simp [thinTask, innerInst, hL.l0, hL.l1, h11, hL.l3, hL.l4, hL.l5, hL.l13, hL.l14, hL.l15,
      hL.l16]
  rw [hargs]
  refine H'.mono le_rfl ?_
  rintro ⟨L2, μ2⟩ hpost
  have hmid := mid_of hpre hM hpost
  refine (loop2 hpre hsp hsw hmid _ (hL.upd 17 (by omega) _)).mono le_rfl ?_
  rintro ⟨L3, μ3⟩ ⟨hseg, hout⟩
  refine ⟨hseg, fun b hb => ?_⟩
  obtain ⟨-, hkept⟩ := hpost
  simp only [thinTask, innerInst] at hkept
  have hSF := SF_length_le hpre
  show μ3 b = μ0 b
  rw [show μ3 b = μ2 b from hout b hb.2, hkept b ⟨by omega, by omega⟩, hM.keep b hb.1]

/-! ## The procedure -/

theorem dupBody_eq : dupBody =
    .seq (.set 13 (.op .add (v 9) (.op .mul (v 0) (v 0)))) (
    .seq (.set 14 (.op .add (v 13) (v 2))) (
    .seq (.set 15 (.op .add (v 14) (v 2))) (
    .seq (.set 16 (.op .add (v 15) (v 2))) (
    .seq (.set 11 (k 0)) (
    .seq (Stmt.for 10 (v 2) body1)
    (.seq (.call Proc.allInstancesF [v 0, v 1, v 11, v 3, v 4, v 5, v 13, v 14, v 15, v 16] 17)
      (Stmt.for 10 (v 2) body2))))))) := rfl

theorem dupSolves_proof : Sol_BX_L7.DupSolves := by
  refine ⟨500, dupBody, by simp, ?_⟩
  intro R lim d x μ0 fr hpre hok
  change DupPre x μ0 fr at hpre
  change (dupNeed [x.N, x.D, x.w, x.U]).Ok lim fr d at hok
  obtain ⟨hword, hcells, hspace, hdepth⟩ := hok
  simp only [dupNeed] at hword hcells hdepth
  have hc4 : 4 ≤ (allInstancesNeedF [x.N, x.D, x.w, x.U]).cells := by simp only [allInstancesNeedF]; omega
  have hsp : fr + x.N * x.N + 3 * x.w + 4 ≤ lim.space := by omega
  have hok' : (allInstancesNeedF [x.N, x.D, x.w, x.U]).Ok lim (fr + x.N * x.N + 3 * x.w)
      (d + 1) := ⟨hword, by omega, hspace, by omega⟩
  have hTin : allInstancesTimeF cShared30 [x.N, x.D, (SF x).length, x.U] ≤
      thinT x.N x.D x.w := by
    have hSF := SF_length_le hpre
    show allInstancesTimeF cShared30 [x.N, x.D, (SF x).length, 1] ≤ _
    exact Finset.le_sup (f := fun w' => allInstancesTimeF cShared30 [x.N, x.D, w', 1])
      (Finset.mem_range.2 (by omega))
  show Ends lim ((programF ++ [dupBody]) ++ R) d dupBody
      ⟨frame ([(x.N : ℤ), x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out] ++ [(fr : ℤ)]), μ0⟩
      (thinT x.N x.D x.w + 500 * (x.w + 1)) (FinalPost x μ0 fr)
  rw [dupBody_eq]
  have hSp : (fr : ℤ) + x.N * x.N + 3 * x.w + 4 ≤ lim.space := by exact_mod_cast hsp
  have hNN : (0 : ℤ) ≤ (x.N : ℤ) * x.N := by positivity
  refine Ends.mono (T := 6 + (4 + (4 + (4 + (2 + ((x.w * 68 + 6) +
    (12 + allInstancesTimeF cShared30 [x.N, x.D, (SF x).length, x.U] + (x.w * 38 + 6))))))))
    ?_ (by omega) (fun _ h => h)
  refine Ends.seq 6 _ (setV ((fr + x.N * x.N : ℕ) : ℤ) ?_ ?_ (by simp) ?_) le_rfl
  · simp
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]; simp; omega
  simp only
  refine Ends.seq 4 _ (setV ((fr + x.N * x.N + x.w : ℕ) : ℤ) ?_ ?_ (by simp) ?_) le_rfl
  · simp
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]; simp; omega
  simp only
  refine Ends.seq 4 _ (setV ((fr + x.N * x.N + 2 * x.w : ℕ) : ℤ) ?_ ?_ (by simp) ?_) le_rfl
  · simp; ring
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]; simp; omega
  simp only
  refine Ends.seq 4 _ (setV ((fr + x.N * x.N + 3 * x.w : ℕ) : ℤ) ?_ ?_ (by simp) ?_) le_rfl
  · simp; ring
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]; simp; omega
  simp only
  refine Ends.seq 2 _ (setV 0 (by simp) (by simp; omega) (by simp) ?_) le_rfl
  simp only
  have hLo : Lo x fr (Function.update (Function.update (Function.update (Function.update
      (Function.update (frame ([(x.N : ℤ), x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out] ++
        [(fr : ℤ)])) 13 ((fr + x.N * x.N : ℕ) : ℤ)) 14 ((fr + x.N * x.N + x.w : ℕ) : ℤ))
        15 ((fr + x.N * x.N + 2 * x.w : ℕ) : ℤ)) 16 ((fr + x.N * x.N + 3 * x.w : ℕ) : ℤ)) 11 0) :=
    ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp⟩
  refine Ends.seq _ _ ((loop1 hpre hsp hspace _ hLo (by simp)).mono le_rfl ?_) le_rfl
  rintro ⟨L, μ⟩ ⟨hL, h11, hM⟩
  exact tail hpre hsp hspace hok' L μ hL h11 hM

end Sol_BX_L7.B1


/-! ===== BX_B2 ===== -/

/-! # (B2) the top procedure: `ProgramSolves bxProb (bxProgram κ) …` from (B1)

Put every new helper lemma inside `namespace Sol_BX_L7.B2` (no `_root_`/absolute `Light.` names):
the final submission concatenates BX_Compiler, BX_Defs, BX_A, BX_B1, BX_B2 into one file.
-/

set_option autoImplicit false

namespace Sol_BX_L7.B2

open Light Light.Filter Light.Sec4 ThreeSumApsp

/-! ## Lists -/

theorem len_flat {A B : ℕ} (f : Fin A → Fin B → ℤ) :
    (List.ofFn fun i => List.ofFn (f i)).flatten.length = A * B := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def]

theorem flat_getD {B : ℕ} : ∀ {A : ℕ} (f : Fin A → Fin B → ℤ) (i : Fin A) (j : Fin B),
    (List.ofFn fun i => List.ofFn (f i)).flatten.getD (i.val * B + j.val) 0 = f i j
  | 0, _, i, _ => i.elim0
  | A + 1, f, i, j => by
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getD_append _ _ _ _ (by simp)]
      simp
    | succ i =>
      have h : ((Fin.succ i : Fin (A + 1)) : ℕ) * B + j = B + (i.val * B + j.val) := by
        simp [Fin.val_succ]; ring
      rw [h, List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_ofFn, Nat.add_sub_cancel_left]
      exact flat_getD (fun i => f i.succ) i j

theorem seg_of_eq {L A B C : List ℤ} {a : ℕ} (h : L = A ++ B ++ C) (ha : a = A.length) :
    Seg (memOf L) a B := by
  intro i hi
  subst h ha
  simp only [memOf]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
  simp

theorem memOf_zero {L : List ℤ} {a : ℕ} (h : L.length ≤ a) : memOf L a = 0 := by
  simp only [memOf]
  exact List.getD_eq_default _ _ h

/-! ## The instance of `dupBody` -/

/-- `X`, row by row. -/
def Xf (z : BXInst) : List ℤ := (List.ofFn fun i => List.ofFn fun t => z.x.X i t).flatten
/-- `Y`, row by row. -/
def Yf (z : BXInst) : List ℤ := (List.ofFn fun t => List.ofFn fun j => z.x.Y t j).flatten
/-- The rows of the positions. -/
def WIl (z : BXInst) : List ℕ := List.ofFn fun a => (z.x.wi a).val
/-- The columns of the positions. -/
def WJl (z : BXInst) : List ℕ := List.ofFn fun a => (z.x.wj a).val

/-- The address of `WI`. -/
def aWI (z : BXInst) : ℕ := 3 + z.N * z.x.D + z.x.D * z.N
/-- The address of the output (= the length of the input). -/
def aOut (z : BXInst) : ℕ := aWI z + z.x.w + z.x.w
/-- The free pointer. -/
def aFr (z : BXInst) : ℕ := aOut z + z.x.w

/-- The instance handed to `dupBody`. -/
def inst (κ : ℕ) (z : BXInst) : ThinInst where
  N := z.N
  D := z.x.D
  w := z.x.w
  U := z.N ^ κ
  x := 3
  y := 3 + z.N * z.x.D
  wi := aWI z
  wj := aWI z + z.x.w
  out := aOut z
  X := Xf z
  Y := Yf z
  WI := WIl z
  WJ := WJl z

theorem input_eq (z : BXInst) : bxProb.input z =
    [(z.N : ℤ), (z.x.D : ℤ), (z.x.w : ℤ)] ++ Xf z ++ (Yf z ++ ((WIl z).map (fun i : ℕ => (i : ℤ)) ++
      (WJl z).map (fun i : ℕ => (i : ℤ)))) := by
  simp [bxProb, BddExp3SUM.ThinProduct, Xf, Yf, WIl, WJl, List.map_ofFn, Function.comp_def]

theorem len_Xf (z : BXInst) : (Xf z).length = z.N * z.x.D := len_flat _
theorem len_Yf (z : BXInst) : (Yf z).length = z.x.D * z.N := len_flat _

theorem input_len (z : BXInst) : (bxProb.input z).length = aOut z := by
  rw [input_eq]
  simp [len_Xf, len_Yf, WIl, WJl, aOut, aWI]
  omega

theorem pre (κ : ℕ) (z : BXInst) (hdom : bxDom κ z) :
    DupPre (inst κ z) (memOf (bxProb.input z)) (aFr z) := by
  obtain ⟨hD1, hDN, hX, hY⟩ := hdom
  have hN1 : 1 ≤ z.N := le_trans (Nat.one_le_pow _ _ hD1) hDN
  have hlen := input_len z
  have hX' := len_Xf z
  have hY' := len_Yf z
  refine
    { N_pos := hN1
      D_pos := hD1
      U_pos := Nat.one_le_pow _ _ hN1
      lenX := len_Xf z
      lenY := len_Yf z
      lenWI := by simp [inst, WIl]
      lenWJ := by simp [inst, WJl]
      segX := ?_
      segY := ?_
      segWI := ?_
      segWJ := ?_
      leX := ?_
      leY := ?_
      ltWI := ?_
      ltWJ := ?_
      belowX := ?_
      belowY := ?_
      belowWI := ?_
      belowWJ := ?_
      belowOut := ?_
      apartX := ?_
      apartY := ?_
      apartWI := ?_
      apartWJ := ?_
      zero := ?_ }
  · exact seg_of_eq (input_eq z) rfl
  · refine seg_of_eq (A := [(z.N : ℤ), (z.x.D : ℤ), (z.x.w : ℤ)] ++ Xf z)
      (C := (WIl z).map (fun i : ℕ => (i : ℤ)) ++ (WJl z).map (fun i : ℕ => (i : ℤ))) ?_ ?_
    · rw [input_eq]; simp [inst]
    · simp [inst, hX']; omega
  · refine seg_of_eq (A := [(z.N : ℤ), (z.x.D : ℤ), (z.x.w : ℤ)] ++ Xf z ++ Yf z)
      (C := (WJl z).map (fun i : ℕ => (i : ℤ))) ?_ ?_
    · rw [input_eq]; simp [inst]
    · simp [inst, hX', hY', aWI]; omega
  · refine seg_of_eq (A := [(z.N : ℤ), (z.x.D : ℤ), (z.x.w : ℤ)] ++ Xf z ++ Yf z ++
      (WIl z).map (fun i : ℕ => (i : ℤ))) (C := []) ?_ ?_
    · rw [input_eq]; simp [inst]
    · simp [inst, hX', hY', aWI, WIl]; omega
  · intro v hv
    simp only [inst, Xf, List.mem_flatten, List.mem_ofFn] at hv
    obtain ⟨l, ⟨i, rfl⟩, hv⟩ := hv
    simp only [List.mem_ofFn] at hv
    obtain ⟨t, rfl⟩ := hv
    have := hX i t
    simp only [inst]
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  · intro v hv
    simp only [inst, Yf, List.mem_flatten, List.mem_ofFn] at hv
    obtain ⟨l, ⟨i, rfl⟩, hv⟩ := hv
    simp only [List.mem_ofFn] at hv
    obtain ⟨t, rfl⟩ := hv
    have := hY i t
    simp only [inst]
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  · intro i hi
    simp only [inst, WIl, List.mem_ofFn] at hi
    obtain ⟨a, rfl⟩ := hi
    exact (z.x.wi a).isLt
  · intro i hi
    simp only [inst, WJl, List.mem_ofFn] at hi
    obtain ⟨a, rfl⟩ := hi
    exact (z.x.wj a).isLt
  all_goals try (simp only [inst, aFr, aOut, aWI]; omega)
  intro i _
  apply memOf_zero
  simp only [inst, aFr] at *
  omega

theorem entry_eq (z : BXInst) (i j : Fin z.N) :
    thinEntry z.N z.x.D (Xf z) (Yf z) i j = ∑ t, z.x.X i t * z.x.Y t j := by
  unfold thinEntry
  have hr : ∀ g : ℕ → ℤ, ((List.range z.x.D).map g).sum = ∑ k ∈ Finset.range z.x.D, g k :=
    fun g => rfl
  rw [hr, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 := flat_getD (fun i t => z.x.X i t) i t
  have h2 := flat_getD (fun t j => z.x.Y t j) t j
  simp only [Xf, Yf] at h1 h2 ⊢
  rw [h1, h2]

theorem answer (z : BXInst) (μ' : ℕ → ℤ)
    (h : Seg μ' (aOut z) (thinOut z.N z.x.D (Xf z) (Yf z) (WIl z) (WJl z))) :
    BddExp3SUM.ThinProduct.output (n := z.N) z.x fun i => μ' ((bxProb.input z).length + i) := by
  intro a
  rw [input_len]
  show μ' (aOut z + a.val) = _
  have ha : a.val < (thinOut z.N z.x.D (Xf z) (Yf z) (WIl z) (WJl z)).length := by
    simp [thinOut, WIl, WJl]
  rw [h a.val ha]
  simp only [thinOut, List.getElem_map, List.getElem_zip, WIl, WJl, List.getElem_ofFn]
  exact entry_eq z _ _

/-! ## The limits -/

/-- The need of the call of `dupBody`. -/
noncomputable def nd (κ : ℕ) (z : BXInst) : Need := dupNeed [z.N, z.x.D, z.x.w, z.N ^ κ]

/-- The number of cells. -/
noncomputable def spaceOf (κ : ℕ) (z : BXInst) : ℕ := aFr z + (nd κ z).cells

/-- The word bound (as a natural number). -/
noncomputable def wordOf (κ : ℕ) (z : BXInst) : ℕ :=
  spaceOf κ z + (nd κ z).word + z.N ^ κ + z.N + z.x.D + z.x.w + 100

/-- The limits of the run on `z`. -/
noncomputable def lims (κ : ℕ) (z : BXInst) : Limits :=
  ⟨(wordOf κ z : ℤ), spaceOf κ z, (nd κ z).depth + 3⟩

theorem std (κ : ℕ) (z : BXInst) : Std (lims κ z) :=
  ⟨by simp only [lims, wordOf]; exact_mod_cast (by omega), by
    simp only [lims, wordOf]; exact_mod_cast (by omega)⟩

/-! ## The run of `topBodyBX κ` -/

theorem body_ends {κ C : ℕ}
    (hsol : SolvesN dupThinTask (programF ++ [dupBody]) programF.length (dupTime C) dupNeed)
    (z : BXInst) (hdom : bxDom κ z) :
    Ends (lims κ z) (bxProgram κ) 1 (topBodyBX κ) ⟨frame [0, 0], memOf (bxProb.input z)⟩
      (dupTime C [z.N, z.x.D, z.x.w, z.N ^ κ] + 4 * κ + 60)
      (fun σ => Seg σ.mem (aOut z) (thinOut z.N z.x.D (Xf z) (Yf z) (WIl z) (WJl z))) := by
  have hpre := pre κ z hdom
  obtain ⟨hD1, hDN, -, -⟩ := hdom
  have hN1 : 1 ≤ z.N := le_trans (Nat.one_le_pow _ _ hD1) hDN
  have hstd := std κ z
  have hlen := input_len z
  set μ := memOf (bxProb.input z) with hμ
  have hμ0 : μ 0 = z.N := by rw [hμ, input_eq]; rfl
  have hμ1 : μ 1 = z.x.D := by rw [hμ, input_eq]; rfl
  have hμ2 : μ 2 = z.x.w := by rw [hμ, input_eq]; rfl
  have hsp : 3 ≤ spaceOf κ z := by simp only [spaceOf, aFr, aOut, aWI]; omega
  have hws : spaceOf κ z + 100 ≤ wordOf κ z := by unfold wordOf; omega
  have hfrs : aFr z ≤ spaceOf κ z := by unfold spaceOf; omega
  have hfr' : 3 + z.N * z.x.D + z.x.D * z.N + z.x.w + z.x.w + z.x.w ≤ spaceOf κ z := by
    simpa only [aFr, aOut, aWI] using hfrs
  unfold topBodyBX
  refine Ends.setToThen (z.N : ℤ) ?_ ⟨?_, ?_⟩
  rotate_left
  · simp [lims, Limits.Addr]; omega
  · simpa using hμ0
  simp only [setLocal]
  refine Ends.setToThen 1 ?_
  simp only [setLocal]
  have hUw : ((z.N ^ κ : ℕ) : ℤ) ≤ (lims κ z).word := by
    simp only [lims, wordOf]; exact_mod_cast (by omega)
  refine Ends.next (4 * κ) ((pow_spec hN1 0 _ κ hUw).mono le_rfl ?_)
  rintro _ rfl
  refine Ends.setToThen (z.x.D : ℤ) ?_ ⟨?_, ?_⟩
  rotate_left
  · simp [lims, Limits.Addr]; omega
  · simpa using hμ1
  simp only [setLocal]
  refine Ends.setToThen (z.x.w : ℤ) ?_ ⟨?_, ?_⟩
  rotate_left
  · simp [lims, Limits.Addr]; omega
  · simpa using hμ2
  simp only [setLocal]
  refine Ends.setToThen ((3 + z.N * z.x.D : ℕ) : ℤ) ?_ ⟨?_, ?_⟩
  rotate_left
  · simp [lims]
    simp only [abs_le, ← Nat.cast_mul]
    omega
  · simp
  simp only [setLocal]
  refine Ends.setToThen ((3 + z.N * z.x.D + z.x.D * z.N : ℕ) : ℤ) ?_ ⟨?_, ?_⟩
  rotate_left
  · simp [lims]
    simp only [abs_le, ← Nat.cast_mul]
    omega
  · simp
  simp only [setLocal]
  refine Ends.setToThen ((aWI z + z.x.w : ℕ) : ℤ) ?_ ⟨?_, ?_⟩
  rotate_left
  · simp [lims]
    simp only [abs_le, ← Nat.cast_mul]
    omega
  · simp [aWI]
  simp only [setLocal]
  refine Ends.setToThen ((aOut z : ℕ) : ℤ) ?_ ⟨?_, ?_⟩
  rotate_left
  · simp [lims, aWI]
    simp only [abs_le, ← Nat.cast_mul]
    omega
  · simp [aWI, aOut]
  simp only [setLocal]
  refine Ends.setToThen ((aFr z : ℕ) : ℤ) ?_ ⟨?_, ?_⟩
  rotate_left
  · simp [lims, aWI, aOut]
    simp only [abs_le, ← Nat.cast_mul]
    omega
  · simp [aFr]
  simp only [setLocal]
  have hok : (dupNeed [z.N, z.x.D, z.x.w, z.N ^ κ]).Ok (lims κ z) (aFr z) 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [lims, wordOf]; exact_mod_cast (by unfold nd; omega)
    · simp only [lims, spaceOf, nd]; omega
    · simp only [lims]; exact_mod_cast (by omega)
    · simp only [lims, nd]; omega
  have hmeets : Meets (lims κ z) (bxProgram κ) programF.length 2
      (dupThinTask.args (inst κ z) ++ [(aFr z : ℤ)]) μ (dupTime C [z.N, z.x.D, z.x.w, z.N ^ κ])
      (dupThinTask.Post (inst κ z) μ (aFr z)) := by
    obtain ⟨body, hb, h⟩ := hsol
    exact ⟨body, getElem?_append_of_eq_some hb _, h [topBodyBX κ] _ 2 (inst κ z) μ (aFr z) hpre hok⟩
  refine Ends.callTo hmeets (fun r μ' hp => hp.1) ?_ ?_ ?_
  · refine ⟨?_, ?_⟩
    · simp [lims]; omega
    · simp [dupThinTask, inst, aOut, aFr, aWI]
  · simp only [lims]; omega
  · simp only [Light.Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-! ## The limits are polynomial in `N + w` -/

theorem small (κ : ℕ) : ∃ s k : ℕ, ∀ z : BXInst, bxDom κ z → Small s k [z.N + z.x.w] (lims κ z) := by
  refine ⟨Nat.size (2500000 + ratParamsF.m₀), 2 * κ + 100, fun z hz => ?_⟩
  obtain ⟨hD1, hDN, -, -⟩ := hz
  have hDle : z.x.D ≤ z.N := le_trans (Nat.le_self_pow (by norm_num) _) hDN
  obtain ⟨M, hMdef⟩ : ∃ M, M = z.N + z.x.w + 1 := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = M ^ (2 * κ + 100) := ⟨_, rfl⟩
  have hM : 1 ≤ M := by omega
  have hN : z.N ≤ M := by omega
  have hN1 : z.N + 1 ≤ M := by omega
  have hD : z.x.D ≤ M := by omega
  have hw : z.x.w ≤ M := by omega
  have hpow : ∀ e, e ≤ 2 * κ + 100 → M ^ e ≤ P := fun e he => hPdef ▸ Nat.pow_le_pow_right hM he
  have hpb : polyBound (Nat.size (2500000 + ratParamsF.m₀)) (2 * κ + 100) [z.N + z.x.w] =
      2 ^ Nat.size (2500000 + ratParamsF.m₀) * P := by
    simp [polyBound, hPdef, hMdef]
  have h1 : 1 ≤ P := hPdef ▸ Nat.one_le_pow _ _ hM
  have hNP : z.N ≤ P := hN.trans (by simpa using hpow 1 (by omega))
  have hDP : z.x.D ≤ P := hD.trans (by simpa using hpow 1 (by omega))
  have hwP : z.x.w ≤ P := hw.trans (by simpa using hpow 1 (by omega))
  have hND : z.N * z.x.D ≤ P :=
    calc z.N * z.x.D ≤ M * M := Nat.mul_le_mul hN hD
      _ = M ^ 2 := by ring
      _ ≤ P := hpow _ (by omega)
  have hDN' : z.x.D * z.N ≤ P := by rw [Nat.mul_comm]; exact hND
  have hNN : z.N * z.N ≤ P :=
    calc z.N * z.N ≤ M * M := Nat.mul_le_mul hN hN
      _ = M ^ 2 := by ring
      _ ≤ P := hpow _ (by omega)
  have hU : z.N ^ κ ≤ P :=
    calc z.N ^ κ ≤ M ^ κ := Nat.pow_le_pow_left hN κ
      _ ≤ P := hpow _ (by omega)
  have hA : ((z.N + 1) ^ 5) ^ 4 ≤ P :=
    calc ((z.N + 1) ^ 5) ^ 4 ≤ (M ^ 5) ^ 4 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left hN1 5) 4
      _ = M ^ 20 := by ring
      _ ≤ P := hpow _ (by omega)
  have hB : z.x.D * (z.N ^ κ * z.N ^ κ) ≤ P :=
    calc z.x.D * (z.N ^ κ * z.N ^ κ) ≤ M * (M ^ κ * M ^ κ) :=
        Nat.mul_le_mul hD (Nat.mul_le_mul (Nat.pow_le_pow_left hN κ) (Nat.pow_le_pow_left hN κ))
      _ = M ^ (2 * κ + 1) := by ring
      _ ≤ P := hpow _ (by omega)
  have hC : ((z.N + 1) ^ 5) ^ 3 * (z.N ^ κ * z.N ^ κ) ≤ P :=
    calc ((z.N + 1) ^ 5) ^ 3 * (z.N ^ κ * z.N ^ κ) ≤ (M ^ 5) ^ 3 * (M ^ κ * M ^ κ) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hN1 5) 3)
          (Nat.mul_le_mul (Nat.pow_le_pow_left hN κ) (Nat.pow_le_pow_left hN κ))
      _ = M ^ (2 * κ + 15) := by ring
      _ ≤ P := hpow _ (by omega)
  have hE : (z.N + 1) ^ 5 * z.N ^ κ ≤ P :=
    calc (z.N + 1) ^ 5 * z.N ^ κ ≤ M ^ 5 * M ^ κ :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hN1 5) (Nat.pow_le_pow_left hN κ)
      _ = M ^ (κ + 5) := by ring
      _ ≤ P := hpow _ (by omega)
  have hF : (z.N + 1) ^ 5 ≤ P :=
    calc (z.N + 1) ^ 5 ≤ M ^ 5 := Nat.pow_le_pow_left hN1 5
      _ ≤ P := hpow _ (by omega)
  have hG : z.N ^ 71 * z.x.D ≤ P :=
    calc z.N ^ 71 * z.x.D ≤ M ^ 71 * M := Nat.mul_le_mul (Nat.pow_le_pow_left hN 71) hD
      _ = M ^ 72 := by ring
      _ ≤ P := hpow _ (by omega)
  have hH : z.N ^ 71 ≤ P :=
    calc z.N ^ 71 ≤ M ^ 71 := Nat.pow_le_pow_left hN 71
      _ ≤ P := hpow _ (by omega)
  have hm : ratParamsF.m₀ ≤ ratParamsF.m₀ * P := Nat.le_mul_of_pos_right _ h1
  have hs : (2500000 + ratParamsF.m₀) * P ≤ 2 ^ Nat.size (2500000 + ratParamsF.m₀) * P :=
    Nat.mul_le_mul_right _ (Nat.lt_size_self _).le
  rw [add_mul] at hs
  have hwd : wordOf κ z ≤ 2 ^ Nat.size (2500000 + ratParamsF.m₀) * P := by
    simp only [wordOf, spaceOf, aFr, aOut, aWI, nd, dupNeed, allInstancesNeedF, wordNeedF]
    omega
  have hsp : spaceOf κ z ≤ wordOf κ z := by unfold wordOf; omega
  have hdp : (nd κ z).depth + 3 ≤ 2 ^ Nat.size (2500000 + ratParamsF.m₀) * P := by
    simp only [nd, dupNeed, allInstancesNeedF]
    omega
  refine ⟨Int.natCast_nonneg _, ?_, ?_, ?_⟩
  · show (wordOf κ z : ℤ) ≤ ((polyBound _ _ [z.N + z.x.w] : ℕ) : ℤ)
    rw [hpb]; exact_mod_cast hwd
  · show spaceOf κ z ≤ polyBound _ _ [z.N + z.x.w]
    rw [hpb]; omega
  · show (nd κ z).depth + 3 ≤ polyBound _ _ [z.N + z.x.w]
    rw [hpb]; omega

/-! ## The conclusion -/

theorem topSolves_proof : Sol_BX_L7.TopSolves := by
  intro κ C hsol
  obtain ⟨s, k, hsmall⟩ := small κ
  refine ⟨s, k, C + 4 * κ + 64, fun z hz => ?_⟩
  have hpre := pre κ z hz
  have hb := body_ends hsol z hz
  have hp : (bxProgram κ)[programF.length + 1]? = some (topBodyBX κ) := by
    simp [bxProgram]
  have hargs : ([Expr.var 1, Expr.var 2].map (·.val ⟨frame [0, 0, 0], memOf (bxProb.input z)⟩)) =
      [0, 0] := by
    simp [Expr.val, frame]
  have hmain : Ends (lims κ z) (bxProgram κ) 0 (mainStmt (programF.length + 1))
      ⟨frame [0, 0, 0], memOf (bxProb.input z)⟩
      (dupTime C [z.N, z.x.D, z.x.w, z.N ^ κ] + 4 * κ + 60 + 4)
      (fun σ => Seg σ.mem (aOut z) (thinOut z.N z.x.D (Xf z) (Yf z) (WIl z) (WJl z))) := by
    refine Ends.call (dupTime C [z.N, z.x.D, z.x.w, z.N ^ κ] + 4 * κ + 60) (by simp [Expr.Safe]) hp (by simp [lims]) ?_ (by simp [Expr.cost]; omega)
    rw [hargs]
    exact hb.mono le_rfl fun _ h => h
  obtain ⟨σ', c, hrun, hc, hQ⟩ := hmain
  have hdt : dupTime C [z.N, z.x.D, z.x.w, z.N ^ κ] = thinT z.N z.x.D z.x.w + C * (z.x.w + 1) := rfl
  refine ⟨lims κ z, σ', c, ⟨hrun, ?_, ?_, hsmall z hz, ?_, answer z σ'.mem hQ⟩⟩
  · have e : (C + 4 * κ + 64) * (z.x.w + 1) = C * (z.x.w + 1) + (4 * κ + 64) * (z.x.w + 1) := by
      ring
    have h4 : 4 * κ + 64 ≤ (4 * κ + 64) * (z.x.w + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hc' : c ≤ thinT z.N z.x.D z.x.w + (C + 4 * κ + 64) * (z.x.w + 1) := by omega
    have := (Nat.cast_le (α := ℝ)).2 hc'
    show (c : ℝ) ≤ (thinT z.N z.x.D z.x.w : ℝ) + ((C + 4 * κ + 64 : ℕ) : ℝ) * ((z.x.w : ℝ) + 1)
    push_cast at this ⊢
    exact this
  · intro v hv
    obtain ⟨hD1, hDN, -, -⟩ := hz
    have hN1 : 1 ≤ z.N := le_trans (Nat.one_le_pow _ _ hD1) hDN
    have hw : z.N + z.x.D + z.x.w + z.N ^ κ ≤ wordOf κ z := by unfold wordOf; omega
    show |v| ≤ (wordOf κ z : ℤ)
    replace hv := (input_eq z).subst (motive := fun L => v ∈ L) hv
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.mem_map] at hv
    rcases hv with rfl | rfl | rfl | hv | hv | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [Nat.abs_cast]; exact_mod_cast (by omega)
    · rw [Nat.abs_cast]; exact_mod_cast (by omega)
    · rw [Nat.abs_cast]; exact_mod_cast (by omega)
    · have := hpre.leX v hv
      have h2 : ((z.N ^ κ : ℕ) : ℤ) ≤ (wordOf κ z : ℤ) := by exact_mod_cast (by omega)
      exact this.trans h2
    · have := hpre.leY v hv
      have h2 : ((z.N ^ κ : ℕ) : ℤ) ≤ (wordOf κ z : ℤ) := by exact_mod_cast (by omega)
      exact this.trans h2
    · have := hpre.ltWI i hi
      rw [Nat.abs_cast]; exact_mod_cast (by simp only [inst] at this; omega)
    · have := hpre.ltWJ i hi
      rw [Nat.abs_cast]; exact_mod_cast (by simp only [inst] at this; omega)
  · simp [verdictOf]

end Sol_BX_L7.B2


/-! ===== Sol_BX_lemma_7 ===== -/

/-!
# BddExp3SUM.lemma_7 — skeleton

`solution` is proved from three sub-lemmas (left open in the skeleton, filled in by separate agents in
`Solutions/BX_A.lean`, `Solutions/BX_B1.lean`, `Solutions/BX_B2.lean`):

* `timeBound : TimeBound` — real analysis (port of `allInstancesTimeF_le`).
* `dupSolves : DupSolves` — the dedup/scatter procedure `dupBody` solves `dupThinTask`.
* `topSolves : TopSolves` — the top procedure gives `ProgramSolves bxProb …`.

The glue below (compiler `Light.solves_of_programSolves`, word size, casts, constants) is complete.
For submission everything is assembled into one file (see the plan).
-/

set_option autoImplicit false

open Light Light.Filter Light.Sec4 ThreeSumApsp

namespace Sol_BX_L7

theorem timeBound : TimeBound := Sol_BX_L7.A.timeBound_proof

theorem dupSolves : DupSolves := Sol_BX_L7.B1.dupSolves_proof

theorem topSolves : TopSolves := Sol_BX_L7.B2.topSolves_proof

/-- `1 + w ≤ N²/D^0.063 + w D^0.437` when `1 ≤ D ≤ D^18 ≤ N`. -/
theorem one_add_w_le (N D w : ℕ) (hD : 1 ≤ D) (hN : D ^ 18 ≤ N) :
    (1 : ℝ) + w ≤ (N : ℝ) ^ 2 / (D : ℝ) ^ ((63 : ℝ) / 1000) +
      w * (D : ℝ) ^ ((437 : ℝ) / 1000) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDN : D ≤ N := le_trans (Nat.le_self_pow (by norm_num) D) hN
  have hDNr : (D : ℝ) ≤ N := by exact_mod_cast hDN
  have hN1 : (1 : ℝ) ≤ N := le_trans hD1 hDNr
  have hpow1 : (D : ℝ) ^ ((63 : ℝ) / 1000) ≤ D := by
    calc (D : ℝ) ^ ((63 : ℝ) / 1000) ≤ (D : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ = D := Real.rpow_one _
  have hpos : (0 : ℝ) < (D : ℝ) ^ ((63 : ℝ) / 1000) := by positivity
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 / (D : ℝ) ^ ((63 : ℝ) / 1000) := by
    rw [le_div_iff₀ hpos, one_mul]
    nlinarith
  have h2 : (w : ℝ) ≤ w * (D : ℝ) ^ ((437 : ℝ) / 1000) := by
    have : (1 : ℝ) ≤ (D : ℝ) ^ ((437 : ℝ) / 1000) := Real.one_le_rpow hD1 (by norm_num)
    have hw : (0 : ℝ) ≤ w := by positivity
    nlinarith
  linarith

/-- The arithmetic of the time bound. -/
theorem time_glue (A K0 : ℝ) (C' : ℕ) (hA0 : 0 ≤ A) (N D w t : ℕ) (hD : 1 ≤ D) (hN : D ^ 18 ≤ N)
    (hT : (thinT N D w : ℝ) ≤ K0 * ((N : ℝ) ^ 2 / (D : ℝ) ^ ((63 : ℝ) / 1000) +
      w * (D : ℝ) ^ ((437 : ℝ) / 1000)))
    (ht : (t : ℝ) ≤ A * ((thinT N D w : ℝ) + C' * (w + 1)) + A) :
    (t : ℝ) ≤ (A * (max K0 0 + C') + A) * ((N : ℝ) ^ 2 / (D : ℝ) ^ ((63 : ℝ) / 1000) +
      w * (D : ℝ) ^ ((437 : ℝ) / 1000)) := by
  have h1w := one_add_w_le N D w hD hN
  generalize (N : ℝ) ^ 2 / (D : ℝ) ^ ((63 : ℝ) / 1000) + w * (D : ℝ) ^ ((437 : ℝ) / 1000) = B
    at hT h1w ⊢
  generalize (thinT N D w : ℝ) = T at hT ht
  have hw0 : (0 : ℝ) ≤ w := by positivity
  have hC'0 : (0 : ℝ) ≤ C' := by positivity
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hT' : T ≤ max K0 0 * B :=
    hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hC : (C' : ℝ) * (w + 1) ≤ C' * B := mul_le_mul_of_nonneg_left (by linarith) hC'0
  have hstep : T + C' * (w + 1) ≤ (max K0 0 + C') * B := by nlinarith
  calc (t : ℝ) ≤ A * (T + C' * (w + 1)) + A := ht
    _ ≤ A * ((max K0 0 + C') * B) + A * B := by
        have := mul_le_mul_of_nonneg_left hstep hA0
        nlinarith
    _ = (A * (max K0 0 + C') + A) * B := by ring

end Sol_BX_L7

open Sol_BX_L7 in
theorem solution :
    ∀ κ : ℕ, ∃ (P : List EndStatement.Instr) (b : ℕ) (K : ℝ),
      ∀ (N : ℕ) (x : BddExp3SUM.ThinInstance N), 1 ≤ x.D → x.D ^ 18 ≤ N →
        (∀ i t, (x.X i t).natAbs ≤ N ^ κ) → (∀ t j, (x.Y t j).natAbs ≤ N ^ κ) →
        ∀ W : ℕ, b * (Nat.log2 (N + x.w) + 1) ≤ W →
          ∃ t : ℕ, (t : ℝ) ≤ K * ((N : ℝ) ^ 2 / (x.D : ℝ) ^ ((63 : ℝ) / 1000) +
              x.w * (x.D : ℝ) ^ ((437 : ℝ) / 1000)) ∧
            BddExp3SUM.ThinProduct.SolvedBy (n := N) x P W t := by
  intro κ
  obtain ⟨C, hC⟩ := dupSolves
  obtain ⟨s, k, C', hP⟩ := topSolves κ C hC
  obtain ⟨K0, hK0⟩ := timeBound
  have hS := Light.solves_of_programSolves hP (r := 1) (fun z => by simp [bxProb])
  set A : ℝ := (timeConst (bxProgram κ) false : ℝ) with hA
  have hA0 : (0 : ℝ) ≤ A := by positivity
  refine ⟨compileProgram (bxProgram κ) (programF.length + 1) false,
    slopeOf (bxProgram κ) false s k 1, A * (max K0 0 + C') + A, ?_⟩
  intro N x hD hN hX hY W hW
  have hdom : bxDom κ ⟨N, x⟩ := ⟨hD, hN, hX, hY⟩
  have hadm : ThreeSumApsp.WordRam.Admissible (slopeOf (bxProgram κ) false s k 1)
      (bxProb.params ⟨N, x⟩) W := by
    simpa [ThreeSumApsp.WordRam.Admissible, bxProb] using hW
  obtain ⟨t, verdict, c, ht, hexec, hans⟩ := hS ⟨N, x⟩ hdom W hadm
  refine ⟨t, ?_, verdict, c, hexec, ?_, ?_⟩
  · -- the time
    exact time_glue A K0 C' hA0 N x.D x.w t hD hN (hK0 N x.D x.w hD hN) ht
  · -- the verdict
    simpa [bxProb, BddExp3SUM.ThinProduct] using hans.1
  · -- the output cells
    have hout := hans.2
    simp only [bxProb] at hout
    convert hout using 2 with a
    simp only [ThreeSumApsp.WordRam.output, List.length_cons]
    generalize (BddExp3SUM.ThinProduct.input x).length = L
    have hL : ((1 + L + a : ℕ) : ℤ) = ((L + 1 : ℕ) : ℤ) + (a : ℤ) := by push_cast; ring
    rw [hL]

