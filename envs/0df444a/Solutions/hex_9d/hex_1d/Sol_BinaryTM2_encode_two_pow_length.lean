-- Prove2me | solution 1 for BinaryTM2.encode_two_pow_length
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:25:56.092904+00:00
-- url     : https://prove2.me/submissions/3f1cfe47-49dc-4b43-9548-b0ae9f5a3c83

import Mathlib
import Definitions.hex_25.hex_73.Def_ExponomialAssortment_FPTAS_Machine
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

open Turing
open HMBinPacking (OutputsWithin)
open ExponomialAssortment.FPTAS (encodeNat encodeInt encodeRat)

namespace RadiusWriter

private inductive Tape | input | count | output
  deriving DecidableEq
private inductive Label | start | read | drain
  deriving DecidableEq

private instance : Fintype Tape where
  elems := {.input,.count,.output}
  complete x := by cases x <;> decide
private instance : Fintype Label where
  elems := {.start,.read,.drain}
  complete x := by cases x <;> decide

private def program : Label → TM2.Stmt (fun _ : Tape => Bool) Label Bool
  | .start =>
      .push .output (fun _ => true) (.push .output (fun _ => false)
      (.push .output (fun _ => true) (.push .output (fun _ => true) (.goto (fun _ => .read)))))
  | .read =>
      .pop .input (fun _ x => x.isSome) (.branch id
        (.push .count (fun _ => false) (.push .output (fun _ => false)
          (.load (fun _ => false) (.goto (fun _ => .read)))))
        (.push .output (fun _ => false) (.push .output (fun _ => true) (.goto (fun _ => .drain)))))
  | .drain =>
      .pop .count (fun _ x => x.isSome) (.branch id
        (.push .output (fun _ => true) (.load (fun _ => false) (.goto (fun _ => .drain))))
        (.push .output (fun _ => false) .halt))

private def machine : TM2ComputableAux Bool Bool where
  tm := { K := Tape, k₀ := .input, k₁ := .output, Γ := fun _ => Bool, Λ := Label,
          main := .start, σ := Bool, initialState := false, m := program }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private def tapeData (xs cs ys : List Bool) : Tape → List Bool
  | .input => xs
  | .count => cs
  | .output => ys

@[simp] private theorem inputData (a b c : List Bool) : tapeData a b c .input = a := rfl
@[simp] private theorem countData (a b c : List Bool) : tapeData a b c .count = b := rfl
@[simp] private theorem outputData (a b c : List Bool) : tapeData a b c .output = c := rfl

@[simp] private theorem updInput (a b c v : List Bool) :
    Function.update (tapeData a b c) Tape.input v = tapeData v b c := by
  funext j; cases j <;> rfl

@[simp] private theorem updCount (a b c v : List Bool) :
    Function.update (tapeData a b c) Tape.count v = tapeData a v c := by
  funext j; cases j <;> rfl

@[simp] private theorem updOutput (a b c v : List Bool) :
    Function.update (tapeData a b c) Tape.output v = tapeData a b v := by
  funext j; cases j <;> rfl

private def cfg (l : Option Label) (xs cs ys : List Bool) : machine.tm.Cfg :=
  ⟨l, false, tapeData xs cs ys⟩

private def next (o : Option machine.tm.Cfg) := o.bind machine.tm.step
private def suffix : List Bool := [true,true,false,true]

private theorem startStep (xs : List Bool) :
    next (some (cfg (some .start) xs [] [])) = some (cfg (some .read) xs [] suffix) := by
  simp [next, cfg, machine, FinTM2.step, TM2.step, program, TM2.stepAux, Option.bind, suffix]
  congr 2
  funext j
  cases j <;> rfl

private theorem readStep (b : Bool) (xs cs ys : List Bool) :
    next (some (cfg (some .read) (b::xs) cs ys)) =
    some (cfg (some .read) xs (false::cs) (false::ys)) := by
  simp [next, cfg, machine, FinTM2.step, TM2.step, program, TM2.stepAux, Option.bind]
  congr 2
  funext j
  cases j <;> rfl

private theorem finishRead (cs ys : List Bool) :
    next (some (cfg (some .read) [] cs ys)) = some (cfg (some .drain) [] cs (true::false::ys)) := by
  simp [next, cfg, machine, FinTM2.step, TM2.step, program, TM2.stepAux, Option.bind]
  congr 2
  funext j
  cases j <;> rfl

private theorem drainStep (cs ys : List Bool) :
    next (some (cfg (some .drain) [] (false::cs) ys)) = some (cfg (some .drain) [] cs (true::ys)) := by
  simp [next, cfg, machine, FinTM2.step, TM2.step, program, TM2.stepAux, Option.bind]
  congr 2
  funext j
  cases j <;> rfl

private theorem finishDrain (ys : List Bool) :
    next (some (cfg (some .drain) [] [] ys)) = some (cfg none [] [] (false::ys)) := by
  simp [next, cfg, machine, FinTM2.step, TM2.step, program, TM2.stepAux, Option.bind]
  congr 2
  funext j
  cases j <;> rfl

private theorem readLoop (xs : List Bool) (n : ℕ) :
    next^[xs.length] (some (cfg (some .read) xs (List.replicate n false)
        (List.replicate n false ++ suffix))) =
    some (cfg (some .read) [] (List.replicate (n+xs.length) false)
        (List.replicate (n+xs.length) false ++ suffix)) := by
  induction xs generalizing n with
  | nil => simp
  | cons b xs ih =>
    simp only [List.length_cons, Function.iterate_succ_apply, readStep]
    simpa [List.replicate_succ, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n+1)

private theorem drainLoop (n : ℕ) (ys : List Bool) :
    next^[n+1] (some (cfg (some .drain) [] (List.replicate n false) ys)) =
    some (cfg none [] [] (false :: (List.replicate n true ++ ys))) := by
  induction n generalizing ys with
  | zero => simpa using finishDrain ys
  | succ n ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ, drainStep, ih]
    rw [List.replicate_succ']
    simp

private theorem powerBits (n : ℕ) : (2 ^ n).bits = List.replicate n false ++ [true] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Nat.bit0_bits _ (by positivity),ih,List.replicate_succ]
    rfl

private theorem code (n : ℕ) : encodeRat (2 ^ n : ℚ) =
    false :: (List.replicate n true ++ true :: false :: (List.replicate n false ++ suffix)) := by
  rw [show (2 ^ n : ℚ) = ((2 ^ n : ℕ) : ℚ) by norm_cast]
  simp only [encodeRat,encodeInt,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,
    Int.natCast_nonneg,not_lt_of_ge,decide_false,encodeNat,powerBits,List.length_append,
    List.length_replicate,List.length_singleton,Nat.one_bits]
  rw [List.replicate_succ']
  simp [suffix,List.append_assoc]

private theorem initial (xs : List Bool) : initList machine.tm xs = cfg (some .start) xs [] [] := by
  unfold initList cfg
  congr 1
  funext j
  cases j <;> rfl

private theorem finalCfg (ys : List Bool) : haltList machine.tm ys = cfg none [] [] ys := by
  unfold haltList cfg
  congr 1
  funext j
  cases j <;> rfl

private theorem computes (xs : List Bool) :
    OutputsWithin machine xs (encodeRat (2 ^ xs.length : ℚ)) (2*xs.length+3) := by
  refine ⟨⟨⟨2*xs.length+3,?_⟩, le_rfl⟩⟩
  have hi : initList machine.tm (xs.map machine.inputAlphabet.symm) = cfg (some .start) xs [] [] :=
    (congrArg (fun v : List Bool => initList machine.tm v) (List.map_id xs)).trans (initial xs)
  have ho (out : List Bool) : haltList machine.tm (out.map machine.outputAlphabet.symm) =
      cfg none [] [] out :=
    (congrArg (fun v : List Bool => haltList machine.tm v) (List.map_id out)).trans (finalCfg out)
  change next^[2*xs.length+3] (some (initList machine.tm (xs.map machine.inputAlphabet.symm))) =
    some (haltList machine.tm ((encodeRat (2^xs.length : ℚ)).map machine.outputAlphabet.symm))
  rw [hi,ho,code]
  have h := readLoop xs 0
  simp only [Nat.zero_add, List.replicate_zero, List.nil_append] at h
  let initialState := some (cfg (some .start) xs [] [])
  have first : next^[xs.length+1] initialState =
      some (cfg (some .read) [] (List.replicate xs.length false)
        (List.replicate xs.length false ++ suffix)) := by
    rw [Function.iterate_succ_apply]
    change next^[xs.length] (next (some (cfg (some .start) xs [] []))) = _
    rw [startStep,h]
  change next^[2*xs.length+3] initialState = _
  rw [show 2*xs.length+3 = (xs.length+1) + (1 + (xs.length+1)) by omega,
    Function.iterate_add_apply next (xs.length+1) (1+(xs.length+1)),
    Function.iterate_add_apply next 1 (xs.length+1),first,Function.iterate_one,finishRead,drainLoop]

end RadiusWriter

theorem solution :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ input : List Bool,
      OutputsWithin M input (encodeRat (2 ^ input.length : ℚ)) (2 * input.length + 3) := ⟨RadiusWriter.machine, RadiusWriter.computes⟩
