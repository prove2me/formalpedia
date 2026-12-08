-- Prove2me | solution 1 for PPSLattice.fig_part_compiler_join
-- status  : ACCEPTED   (disprove)
-- author  : @studer
-- created : 2026-12-08T21:11:16.684677+00:00
-- url     : https://prove2.me/submissions/27c5e7f0-98cd-49e4-92a5-6941662a8f22

import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts

set_option autoImplicit false

namespace QAlgorithms.Complexity
open Function Turing Turing.TM2

private abbrev Instr := Turing.TM2.Stmt (fun _ : Unit => Bool) Unit Bool

/-- Push the bits in reverse order so that the finished stack reads in the original order. -/
private def writeWord : Str → Instr → Instr
  | [], q => q
  | b :: w, q => writeWord w (.push () (fun _ => b) q)

private theorem stepAux_writeWord (w : Str) (q : Instr) (v : Bool) (s : Str) :
    Turing.TM2.stepAux (writeWord w q) v (fun _ => s) =
      Turing.TM2.stepAux q v (fun _ => w ++ s) := by
  induction w generalizing q s with
  | nil => rfl
  | cons b w ih =>
    rw [writeWord, ih, Turing.TM2.stepAux]
    congr 1

private def constantProgram (w : Str) : Instr :=
  .pop () (fun _ b => b.isSome) (.branch id (.goto (fun _ => ())) (writeWord w .halt))

private def constantMachine (w : Str) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := constantProgram w

private def clearingCfg (w : Str) (v : Bool) (s : Str) : (constantMachine w).Cfg where
  l := some ()
  var := v
  stk _ := s

private theorem step_cons (w : Str) (v b : Bool) (s : Str) :
    (constantMachine w).step (clearingCfg w v (b :: s)) =
      some (clearingCfg w true s) := by
  change some (Turing.TM2.stepAux (constantProgram w) v (fun _ => b :: s)) = _
  simp only [constantProgram, Turing.TM2.stepAux, List.head?_cons, Option.isSome_some,
    List.tail_cons, id_eq, Bool.cond_true, clearingCfg]
  congr 1

private theorem step_nil (w : Str) (v : Bool) :
    (constantMachine w).step (clearingCfg w v []) =
      some (haltList (constantMachine w) w) := by
  change some (Turing.TM2.stepAux (constantProgram w) v (fun _ => [])) = _
  have hu :
      Function.update (fun _ : Unit => ([] : Str)) () [] = (fun _ : Unit => ([] : Str)) := by
    funext k
    cases k
    simp
  simp only [constantProgram, Turing.TM2.stepAux, List.head?_nil, Option.isSome_none,
    List.tail_nil, id_eq, Bool.cond_false, hu, stepAux_writeWord, List.append_nil]
  unfold haltList
  congr 1

private theorem init_eq (w s : Str) :
    initList (constantMachine w) s = clearingCfg w false s := by
  unfold initList clearingCfg
  congr 1

private theorem run_clearing (w s : Str) (v : Bool) :
    (flip bind (constantMachine w).step)^[s.length + 1]
      (some (clearingCfg w v s)) = some (haltList (constantMachine w) w) := by
  induction s generalizing v with
  | nil =>
    change (constantMachine w).step (clearingCfg w v []) = _
    exact step_nil w v
  | cons b s ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (constantMachine w).step)^[s.length + 1]
      ((constantMachine w).step (clearingCfg w v (b :: s))) = _
    rw [step_cons]
    exact ih true

/-- Clearing one stack takes one step per input bit; the fixed word is then emitted
by a single finite statement in the final step. -/
private theorem polyTimeComputable_const (w : Str) : PolyTimeComputable (fun _ : Str => w) := by
  refine ⟨{ tm := constantMachine w
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun s => ?_ }⟩
  change TM2OutputsInTime (constantMachine w) (s.map id) (some (w.map id))
    ((Polynomial.X + 1 : Polynomial ℕ).eval s.length)
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  refine { steps := s.length + 1, steps_le_m := le_rfl, evals_in_steps := ?_ }
  change (flip bind (constantMachine w).step)^[s.length + 1]
    (some (initList (constantMachine w) (@List.map Bool Bool id s))) =
      some (haltList (constantMachine w) (@List.map Bool Bool id w))
  rw [List.map_id s, List.map_id w, init_eq]
  exact run_clearing w s false

end QAlgorithms.Complexity

open QAlgorithms.Complexity

namespace PPSLattice.JoinAudit

def firstCircuit : RestrictedDec.Circuit := ⟨[], [1]⟩
def secondCircuit : RestrictedDec.Circuit := ⟨[(1, 1)], []⟩
def firstCompiler : Str → RestrictedDec.Circuit := fun _ => firstCircuit
def secondCompiler : Str → RestrictedDec.Circuit := fun _ => secondCircuit
def firstSize : ℕ → ℕ → ℕ → ℕ → ℕ := fun _ _ _ _ => 0
def secondSize : ℕ → ℕ → ℕ → ℕ → ℕ := fun _ _ _ _ => 1

def firstOutput : FigFun := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b => firstCircuit.eval b
def secondOutput : FigFun := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b => secondCircuit.eval b

def positiveExampleCode : Str :=
  figCode 1 1 1 2 (m := 1 * Nat.clog 2 2) 0 0 0 0 0 0 1 [false] [0, 0]

example : figInputLen positiveExampleCode = 1 := by decide
example : firstCircuit.eval [false] ++ secondCircuit.eval [false] = [false] := by decide
example : (joinFigCompiler firstCompiler secondCompiler positiveExampleCode).eval [false] =
    [true] := by decide

theorem joinedCompilerInvalid :
    ¬ FigPartCompilerValid (figPartAdd firstOutput secondOutput)
      (joinFigCompiler firstCompiler secondCompiler) (joinFigSize firstSize secondSize) := by
  intro valid
  have hPrime : Nat.Prime 2 := by decide
  have hIndex : 1 ∈ Finset.Icc (1 : ℕ) 1 := by decide
  have hMessage : ([false] : Str).length = 1 := rfl
  have hCoins : ([0, 0] : List ℕ).length = Nat.clog 2 1 * (1 * Nat.clog 2 2) + 1 * 1 + 1 := by decide
  have hCoinBound : ∀ x ∈ ([0, 0] : List ℕ), x < 2 ^ (Nat.clog 2 2 + 1) / 2 := by
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    subst x
    decide
  have hInput : ([false] : Str).length = 1 * (1 * Nat.clog 2 2) * Nat.clog 2 2 := by decide
  have hEval := (valid.2.2 1 1 1 2 hPrime 0 0 0 0 0 0 1 [false] [0, 0]
    hIndex hMessage hCoins hCoinBound).2 [false] hInput
  change (joinFigCompiler firstCompiler secondCompiler positiveExampleCode).eval [false] =
    firstCircuit.eval [false] ++ secondCircuit.eval [false] at hEval
  exact (by decide : (joinFigCompiler firstCompiler secondCompiler positiveExampleCode).eval
    [false] ≠ firstCircuit.eval [false] ++ secondCircuit.eval [false]) hEval

theorem firstCompilerValid (constant_poly : ∀ bits : Str, PolyTimeComputable (fun _ => bits)) :
    FigPartCompilerValid firstOutput firstCompiler firstSize := by
  refine ⟨⟨_, constant_poly firstCircuit.code, fun _ => rfl⟩,
    ⟨_, constant_poly (encNat 0), fun _ => rfl⟩, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨Nat.zero_le _, fun _ _ => rfl⟩

theorem secondCompilerValid (constant_poly : ∀ bits : Str, PolyTimeComputable (fun _ => bits)) :
    FigPartCompilerValid secondOutput secondCompiler secondSize := by
  refine ⟨⟨_, constant_poly secondCircuit.code, fun _ => rfl⟩,
    ⟨_, constant_poly (encNat 1), fun _ => rfl⟩, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨le_rfl, fun _ _ => rfl⟩

end PPSLattice.JoinAudit

open PPSLattice PPSLattice.JoinAudit QAlgorithms.Complexity

theorem solution :
    ¬ (∀ (F G : FigFun) (K₁ K₂ : Str → RestrictedDec.Circuit)
      (s₁ s₂ : ℕ → ℕ → ℕ → ℕ → ℕ),
      FigPartCompilerValid F K₁ s₁ → FigPartCompilerValid G K₂ s₂ →
        FigPartCompilerValid (figPartAdd F G) (joinFigCompiler K₁ K₂) (joinFigSize s₁ s₂)) := by
  intro join
  exact joinedCompilerInvalid (join firstOutput secondOutput firstCompiler secondCompiler
    firstSize secondSize (firstCompilerValid polyTimeComputable_const) (secondCompilerValid polyTimeComputable_const))
