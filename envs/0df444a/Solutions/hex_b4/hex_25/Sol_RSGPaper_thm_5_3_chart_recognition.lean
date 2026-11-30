-- Prove2me | solution 1 for RSGPaper.thm_5_3_chart_recognition
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T06:42:09.193761+00:00
-- url     : https://prove2.me/submissions/75ba66cd-a73c-4dac-a98a-f13181c3e00b

import Definitions.hex_08.hex_ff.Def_rsg_paper_chart_checker
import Theorems.hex_d1.hex_8d.Thm_RSGPaper_chart_checker_sound
import Theorems.hex_c4.hex_ca.Thm_RSGPaper_chart_checker_complete
import Theorems.hex_03.hex_1a.Thm_RSGPaper_chart_checker_polytime
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib

section

set_option autoImplicit false

namespace RSGPaper.EIGFormulaData

open RSGRecognition

def width (n : ℕ) : ℕ := n.log2 + 1

end RSGPaper.EIGFormulaData

end

section

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace RSGPaper.VIGNumericVertices

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem productList_poly {A B C : Type} [Coding A] [Coding B] [Coding C] [Inhabited A]
    [Inhabited B] {as : C → List A} {bs : C → List B} (ha : Poly as) (hb : Poly bs) :
    Poly (fun x => List.product (as x) (bs x)) := by
  unfold List.product
  apply Poly.list_flatMap _ ha
  exact Poly.list_map (by fun_prop) (hb.comp Poly.fst)

end RSGPaper.VIGNumericVertices

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGNumericVertices

@[fun_prop] theorem bits_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩

def widthFuel (n : ℕ) : List Bool := if n = 0 then [false] else n.bits

theorem widthFuel_length (n : ℕ) : (widthFuel n).length = EIGFormulaData.width n := by
  unfold widthFuel EIGFormulaData.width
  by_cases zero : n = 0
  · simp [zero]
  · rw [if_neg zero, Nat.size_eq_bits_len]
    have upper := Nat.size_le.mpr (Nat.lt_log2_self (n := n))
    have lower := Nat.lt_size.mpr (Nat.log2_self_le zero)
    omega

@[fun_prop] theorem powerOfTwo_poly : Poly powerOfTwo := by
  have zeros : Poly (fun xs : List Bool => xs.map (fun _ => false)) :=
    Poly.list_map (f := fun _ _ => false) (OAI.MetricKMedian.Binary.Automatic.Poly.const false) Poly.identity
  exact bits_value_poly.comp (Poly.list_append.comp (zeros.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const [true])))

theorem powerOfTwo_value (digits : List Bool) : powerOfTwo digits = 2 ^ digits.length := by
  induction digits with
  | nil => decide
  | cons b xs ih =>
    change Word.value (false :: (xs.map (fun _ => false) ++ [true])) = 2 ^ (xs.length + 1)
    rw [Word.value_cons, ← powerOfTwo, ih, Nat.pow_succ]
    simp [Nat.mul_comm]

@[fun_prop] theorem boundedRange_poly : Poly (fun x : List Bool × ℕ => boundedRange x.1 x.2) :=
  parser_take_poly.comp ((Poly.list_indices.comp Poly.fst).pair Poly.snd)

theorem boundedRange_eq (fuel : List Bool) {n : ℕ} (enough : n ≤ fuel.length) :
    boundedRange fuel n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left enough]

theorem range_poly {C : Type} [Coding C] {fuel : C → List Bool} {n : C → ℕ}
    (hf : Poly fuel) (hn : Poly n) (enough : ∀ x, n x ≤ (fuel x).length) : Poly (fun x => List.range (n x)) := by
  let computed := boundedRange_poly.comp (hf.pair hn)
  exact ⟨computed.program.congr _ (fun x => boundedRange_eq (fuel x) (enough x))⟩

@[fun_prop] theorem budgetPower_poly (p : ℕ) : Poly (budgetPower p) := by
  induction p with
  | zero => exact OAI.MetricKMedian.Binary.Automatic.Poly.const [false]
  | succ p ih =>
    exact Poly.list_map (f := fun _ (_ : Bool × Bool) => false) (OAI.MetricKMedian.Binary.Automatic.Poly.const false)
      (productList_poly Poly.identity ih)

theorem budgetPower_length (p : ℕ) (fuel : List Bool) : (budgetPower p fuel).length = fuel.length ^ p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have lengthProduct : (fuel.product (budgetPower p fuel)).length = fuel.length * (budgetPower p fuel).length :=
      List.length_product _ _
    simp [budgetPower, lengthProduct, ih, pow_succ, Nat.mul_comm]

@[fun_prop] theorem scaleTwo_poly (p : ℕ) : Poly (scaleTwo p) := by
  induction p with
  | zero => exact Poly.identity
  | succ p ih => exact Poly.list_append.comp (ih.pair ih)

theorem scaleTwo_length (p : ℕ) (fuel : List Bool) : (scaleTwo p fuel).length = 2 ^ p * fuel.length := by
  induction p with
  | zero => simp [scaleTwo]
  | succ p ih => simp only [scaleTwo, List.length_append, ih, pow_succ]; ring

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.ChartParser

open RSGRecognition
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_drop_poly parser_take_poly)

@[fun_prop] theorem unary_poly : Poly unary := by
  unfold unary
  exact Poly.list_findIdx (f := fun _ b => !b) (Poly.bool_not.comp Poly.snd) Poly.identity

@[fun_prop] theorem payload_poly : Poly payload := by
  unfold payload
  exact parser_drop_poly.comp (Poly.identity.pair (by fun_prop))

@[fun_prop] theorem split_poly : Poly split := by
  unfold split
  exact (parser_take_poly.comp (payload_poly.pair unary_poly)).pair
    (parser_drop_poly.comp (payload_poly.pair unary_poly))

@[fun_prop] theorem parse_poly : Poly parse := by
  have g : Poly (fun w => (split w).1) := Poly.fst.comp split_poly
  have ch : Poly (fun w => (split w).2) := Poly.snd.comp split_poly
  have d := unary_poly.comp ch
  have labels := payload_poly.comp ch
  exact (unary_poly.comp g).pair (d.pair ((unary_poly.comp labels).pair
    ((payload_poly.comp g).pair (payload_poly.comp labels))))

theorem unary_prefix (n : ℕ) (rest : Word) :
    unary (List.replicate n true ++ [false] ++ rest) = n := by
  unfold unary
  induction n with
  | zero => rfl
  | succ n ih =>
    have smaller : (List.replicate n true ++ false :: rest).findIdx (!·) = n := by
      simpa only [List.append_assoc, List.singleton_append] using ih
    simp [List.replicate_succ, List.findIdx_cons, smaller]

theorem payload_prefix (n : ℕ) (rest : Word) :
    payload (List.replicate n true ++ [false] ++ rest) = rest := by
  rw [payload, unary_prefix]
  have width : (List.replicate n true ++ [false]).length = n + 1 := by simp
  rw [← width, List.drop_left]

theorem split_frame (bits rest : Word) : split (frame bits ++ rest) = (bits, rest) := by
  have len : unary (frame bits ++ rest) = bits.length := by
    simpa only [frame, List.append_assoc] using unary_prefix bits.length (bits ++ rest)
  have body : payload (frame bits ++ rest) = bits ++ rest := by
    unfold frame
    simpa only [List.append_assoc] using payload_prefix bits.length (bits ++ rest)
  simp only [split, len, body, List.take_left, List.drop_left]

theorem parse_correct {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) :
    parse (chartInstanceWord G adj ch) =
      (n, ch.d, ch.r, (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => @decide (G.Adj i j) (adj i j)).flatten,
        (List.ofFn fun i : Fin n => bitsOf (ch.coord i).1 ++ bitsOf (ch.coord i).2).flatten) := by
  unfold parse chartInstanceWord
  rw [split_frame]
  dsimp only
  have graphSize : unary (graphWord G adj) = n := unary_prefix _ _
  have graphData : payload (graphWord G adj) = (List.ofFn fun i : Fin n =>
      List.ofFn fun j : Fin n => @decide (G.Adj i j) (adj i j)).flatten := payload_prefix _ _
  have chartShape : chartWord ch = List.replicate ch.d true ++ [false] ++
      (List.replicate ch.r true ++ [false] ++
        (List.ofFn fun i : Fin n => bitsOf (ch.coord i).1 ++ bitsOf (ch.coord i).2).flatten) := by
    simp only [chartWord, List.append_assoc]
  rw [graphSize, graphData, chartShape, unary_prefix, payload_prefix, unary_prefix, payload_prefix]

end RSGPaper.ChartParser

end

section

set_option autoImplicit false

namespace RSGPaper.ChartTime

open RSGRecognition

theorem chart_card {n : ℕ} (ch : BinaryChart (Fin n)) : n = 2 ^ (ch.d + ch.r) := by
  have card := Fintype.card_congr ch.coord
  simpa [Fintype.card_prod, Fintype.card_fun, pow_add] using card

theorem monotone {β : Type} {out : β → Word} {M : Turing.TM2ComputableAux Bool Bool}
    {f : Word → β} {w : Word} {T U : ℝ} (h : RunsWithin out M f w T) (le : T ≤ U) :
    RunsWithin out M f w U := by
  obtain ⟨m, bound, finish⟩ := h
  exact ⟨m, bound.trans le, finish⟩

theorem candidate_bits (d r : ℕ) (hr : 0 < r) :
    (2 * d + 1) * ((d + 1) * r) * r + (d + 1) * r ≤ 3 * ((d + 1) ^ 2 * r ^ 2) := by
  let z := (d + 1) * r
  have positive : 1 ≤ z := Nat.mul_pos (by omega) hr
  have leading : 2 * d + 1 ≤ 2 * (d + 1) := by omega
  calc
    _ ≤ (2 * (d + 1)) * z * r + z := Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ leading)) _
    _ = 2 * (z * z) + z := by dsimp [z]; ring
    _ ≤ 2 * (z * z) + (z * z) := Nat.add_le_add_left
      (show z ≤ z * z by simpa using Nat.mul_le_mul_left z positive) _
    _ = _ := by dsimp [z]; ring

end RSGPaper.ChartTime

end

section

set_option autoImplicit false

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open ChartParser
open EIGNumericRuntime
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

@[fun_prop] theorem read_poly : Poly read := parse_poly.pair Poly.identity

@[fun_prop] theorem d_poly : Poly d := by unfold d; fun_prop
@[fun_prop] theorem r_poly : Poly r := by unfold r; fun_prop

private theorem flat_length {α : Type} {n : ℕ} (rows : Fin n → List α) (k : ℕ) (width : ∀ i, (rows i).length = k) :
    (List.ofFn rows).flatten.length = n * k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, width, ih _ (fun i => width i.succ), Nat.succ_mul, add_comm]

theorem input_length {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) :
    (chartInstanceWord G isAdj ch).length =
      2 * (n + 1 + n * n) + 1 + (ch.d + ch.r + 2 + n * (ch.d + ch.r)) := by
  unfold chartInstanceWord frame graphWord chartWord
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  rw [flat_length _ n (by intro j; simp), flat_length _ (ch.d + ch.r) (by intro j; simp [RSGPaper.bitsOf])]
  omega

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false

namespace RSGPaper.TimedMachine

open RSGRecognition
open OAI.MetricKMedian.Binary
open Turing

structure Program {A B : Type} (ea : A → Word) (eb : B → Word) (f : A → B) (time : A → ℕ) where
  machine : Machine
  outputs : ∀ a, TM2OutputsInTime machine.tm (ea a) (some (eb (f a))) (time a)

variable {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
  {f : A → B} {g : B → C} {T : A → ℕ} {U : B → ℕ}

def ofPoly (p : PolyProgram ea eb f) : Program ea eb f (fun a => p.time.eval (ea a).length) :=
  ⟨p.machine, p.outputs⟩

def aux (p : Program ea eb f T) : TM2ComputableAux Bool Bool where
  tm := p.machine.tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem runsWithin {B : Type} {f : Word → B} {out : B → Word} {T : Word → ℕ}
    (p : Program id out f T) (w : Word) :
    RunsWithin out (aux p) f w (T w) := by
  refine ⟨T w, le_rfl, ?_⟩
  constructor
  have h := p.outputs w
  dsimp only [aux, Machine.tm, Equiv.refl] at h ⊢
  simpa only [List.map_id, id_eq] using h

def enlarge (p : Program ea eb f T) (T' : A → ℕ) (le : ∀ a, T a ≤ T' a) : Program ea eb f T' where
  machine := p.machine
  outputs a :=
    let h := p.outputs a
    { h.toEvalsTo with steps_le_m := h.steps_le_m.trans (le a) }

def compose (p : Program ea eb f T) (q : Program eb ec g U) :
    Program ea ec (g ∘ f) (fun a => T a + (2 * (eb (f a)).length + 2) + U (f a)) where
  machine := Compose.machine p.machine q.machine
  outputs a := by
    let hp := p.outputs a
    let hq := q.outputs (f a)
    have tp : Trace p.machine.step hp.steps (p.machine.initialCfg (ea a)) (p.machine.finalCfg (eb (f a))) :=
      Trace.of_iterate hp.evals_in_steps
    have tq : Trace q.machine.step hq.steps (q.machine.initialCfg (eb (f a))) (q.machine.finalCfg (ec (g (f a)))) :=
      Trace.of_iterate hq.evals_in_steps
    have h := Compose.run p.machine q.machine tp tq
    refine ⟨⟨_, h.iterate_eq⟩, ?_⟩
    have bp := hp.steps_le_m
    have bq := hq.steps_le_m
    change hp.steps + 2 * (eb (f a)).length + 2 + hq.steps ≤ _
    omega

noncomputable def boundedLoop {body : A → B ⊕ A}
    (p : PolyProgram ea (encodeLoop ea eb) body) (U' : A → ℕ)
    (finish : ∀ a, BoundedRun ea body (T a) (U' a) a (f a)) : Program ea eb f (fun a => U' a * p.passTime (T a)) where
  machine := Loop.machine p.machine
  outputs a := Classical.choice <| by
    obtain ⟨steps, bound, track⟩ := p.run_loop (finish a)
    exact ⟨⟨⟨steps, track.iterate_eq⟩, bound⟩⟩

end RSGPaper.TimedMachine

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.TimedSearch

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open TimedMachine

variable {A : Type} [Coding A] [Inhabited A]

abbrev State (A : Type) := A × ℕ × ℕ × Bool

def next (test : A → ℕ → Bool) (s : State A) : State A :=
  (s.1, s.2.1, s.2.2.1 + 1, s.2.2.2 || test s.1 s.2.2.1)

def stop (s : State A) : Bool := decide (s.2.1 ≤ s.2.2.1)

def body (test : A → ℕ → Bool) (s : State A) : Bool ⊕ State A :=
  if stop s then .inl s.2.2.2 else .inr (next test s)

noncomputable def bodyProgram {test : A → ℕ → Bool}
    (ht : Poly (fun x : A × ℕ => test x.1 x.2)) :
    PolyProgram enc (encodeLoop enc Computability.encodeBool) (body test) := by
  have stopped : Poly (stop : State A → Bool) := by unfold stop; fun_prop
  have advanced : Poly (next test) := by
    have check : Poly (fun x : State A => test x.1 x.2.2.1) :=
      ht.comp (g := fun x : State A => (x.1, x.2.2.1)) (by fun_prop)
    unfold next
    fun_prop
  let answer : PolyProgram (enc : State A → List Bool) Computability.encodeBool (fun x => x.2.2.2) :=
    (by fun_prop : Poly (fun x : State A => x.2.2.2)).program
  let pass := advanced.program.comp (PolyProgram.injectRight (enc : State A → List Bool) Computability.encodeBool)
  let finish := answer.comp (PolyProgram.injectLeft (enc : State A → List Bool) Computability.encodeBool)
  exact (PolyProgram.ite stopped.program pass finish).congr _ (fun _ => rfl)

def result (test : A → ℕ → Bool) (s : State A) : Bool :=
  s.2.2.2 || ((List.range (s.2.1 - s.2.2.1)).any (fun j => test s.1 (s.2.2.1 + j)))

theorem result_stop (test : A → ℕ → Bool) (a : A) (cap i : ℕ) (keep : Bool) (done : cap ≤ i) :
    result test (a, cap, i, keep) = keep := by simp [result, Nat.sub_eq_zero_of_le done]

theorem result_next (test : A → ℕ → Bool) (a : A) (cap i : ℕ) (keep : Bool) (running : i < cap) :
    result test (next test (a, cap, i, keep)) = result test (a, cap, i, keep) := by
  change ((keep || test a i) || (List.range (cap - (i + 1))).any (fun j => test a (i + 1 + j))) =
    (keep || (List.range (cap - i)).any (fun j => test a (i + j)))
  have iff (x y : Bool) (eq : (x = true ↔ y = true)) : x = y := by
    cases x <;> cases y <;> simp_all
  apply iff
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro ((h | h) | ⟨j, hj, ok⟩)
    · exact Or.inl h
    · exact Or.inr ⟨0, by omega, by simpa using h⟩
    · exact Or.inr ⟨j + 1, by omega, by
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact ok⟩
  · rintro (h | ⟨j, hj, ok⟩)
    · exact Or.inl (Or.inl h)
    · cases j with
      | zero => exact Or.inl (Or.inr (by simpa using ok))
      | succ j =>
        exact Or.inr ⟨j, by omega, by
          rw [show i + 1 + j = i + j.succ by omega]
          exact ok⟩

def stateSize (s : State A) : ℕ := 2 * (enc s.1).length + 4 * s.2.1.bits.length + 4

theorem state_length (a : A) (cap i : ℕ) (keep : Bool) (bound : i ≤ cap) :
    (enc ((a, cap, i, keep) : State A)).length ≤ stateSize (a, cap, i, keep) := by
  change (encodePair enc (encodePair Nat.bits (encodePair Nat.bits encodeBool)) (a, cap, i, keep)).length ≤ _
  simp only [stateSize, encodePair_length]
  have le := NatBinary.length_mono bound
  have last : (encodeBool keep).length = 1 := rfl
  omega

theorem run (test : A → ℕ → Bool) (a : A) (cap i : ℕ) (keep : Bool) (bound : i ≤ cap) :
    BoundedRun enc (body test) (stateSize (a, cap, i, keep)) (cap - i + 1)
      (a, cap, i, keep) (result test (a, cap, i, keep)) := by
  by_cases done : cap ≤ i
  · rw [result_stop test a cap i keep done, Nat.sub_eq_zero_of_le done]
    exact .stop (state_length a cap i keep bound) (by simp [body, stop, done])
  · have running : i < cap := by omega
    have nextProof := run test a cap (i + 1) (keep || test a i) (by omega)
    have step : body test (a, cap, i, keep) = .inr (a, cap, i + 1, keep || test a i) := by
      simp [body, stop, done, next]
    have normalized := BoundedRun.step (state_length a cap i keep bound) step nextProof
    have slots : cap - (i + 1) + 1 + 1 = cap - i + 1 := by omega
    rw [slots] at normalized
    have same := result_next test a cap i keep running
    change result test (a, cap, i + 1, keep || test a i) = result test (a, cap, i, keep) at same
    rwa [same] at normalized
termination_by cap - i

noncomputable def searchProgram {test : A → ℕ → Bool} (ht : Poly (fun x : A × ℕ => test x.1 x.2)) :
    Program enc Computability.encodeBool (result test)
      (fun s => (s.2.1 - s.2.2.1 + 1) * (bodyProgram ht).passTime
        (if s.2.2.1 ≤ s.2.1 then stateSize s else (enc s).length)) :=
  boundedLoop (bodyProgram ht) (fun s => s.2.1 - s.2.2.1 + 1) (fun s => by
    obtain ⟨a, cap, i, keep⟩ := s
    by_cases le : i ≤ cap
    · rw [if_pos le]
      exact run test a cap i keep le
    · have done : cap ≤ i := by omega
      rw [if_neg le, Nat.sub_eq_zero_of_le done, result_stop test a cap i keep done]
      exact .stop le_rfl (by simp [body, stop, done]))

end RSGPaper.TimedSearch

end

section

set_option autoImplicit false

namespace RSGPaper.SearchBound

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open TimedMachine
open TimedSearch
open Polynomial

variable {A : Type} [Coding A] [Inhabited A]

def seed (input : Word → A) (cap : Word → ℕ) (w : Word) : State A :=
  (input w, cap w, 0, false)

def decideSearch (input : Word → A) (cap : Word → ℕ) (test : A → ℕ → Bool) (w : Word) : Bool :=
  result test (seed input cap w)

theorem decide_iff (input : Word → A) (cap : Word → ℕ) (test : A → ℕ → Bool) (w : Word) :
    decideSearch input cap test w = true ↔ ∃ i < cap w, test (input w) i = true := by
  simp [decideSearch, seed, result, List.any_eq_true]

noncomputable def seedProgram {input : Word → A} {cap : Word → ℕ}
    (hi : Poly input) (hc : Poly cap) : PolyProgram id (enc : State A → Word) (seed input cap) :=
  let init : Poly (seed input cap) :=
    hi.pair (hc.pair ((OAI.MetricKMedian.Binary.Automatic.Poly.const (0 : ℕ)).pair
      (OAI.MetricKMedian.Binary.Automatic.Poly.const false)))
  BooleanLists.packProgram.comp init.program

noncomputable def time {input : Word → A} {cap : Word → ℕ} {test : A → ℕ → Bool}
    (hi : Poly input) (hc : Poly cap) (ht : Poly (fun x : A × ℕ => test x.1 x.2)) (w : Word) : ℕ :=
  (seedProgram hi hc).time.eval w.length + (2 * (enc (seed input cap w)).length + 2) +
    (cap w + 1) * (bodyProgram ht).passTime (stateSize (seed input cap w))

noncomputable def program {input : Word → A} {cap : Word → ℕ} {test : A → ℕ → Bool}
    (hi : Poly input) (hc : Poly cap) (ht : Poly (fun x : A × ℕ => test x.1 x.2)) :
    Program id Computability.encodeBool (decideSearch input cap test) (time hi hc ht) := by
  let p := TimedMachine.compose (ofPoly (seedProgram hi hc)) (searchProgram ht)
  have same (w : Word) :
      (seedProgram hi hc).time.eval w.length + (2 * (enc (seed input cap w)).length + 2) +
        ((seed input cap w).2.1 - (seed input cap w).2.2.1 + 1) *
          (bodyProgram ht).passTime
            (if (seed input cap w).2.2.1 ≤ (seed input cap w).2.1 then
              stateSize (seed input cap w) else (enc (seed input cap w)).length) =
        time hi hc ht w := by
    simp [time, seed]
  exact TimedMachine.enlarge p (time hi hc ht) (fun w => (same w).le)

theorem poly_power (p : ℕ[X]) : ∃ C : ℕ, ∀ x : ℕ, p.eval x ≤ (x + 2) ^ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hp⟩ := hp
    obtain ⟨D, hq⟩ := hq
    let E := max C D
    refine ⟨E + 1, fun x => ?_⟩
    have left := (hp x).trans (Nat.pow_le_pow_right (by omega : 0 < x + 2) (le_max_left C D))
    have right := (hq x).trans (Nat.pow_le_pow_right (by omega : 0 < x + 2) (le_max_right C D))
    rw [eval_add, pow_succ]
    calc
      _ ≤ (x + 2) ^ E + (x + 2) ^ E := Nat.add_le_add left right
      _ = (x + 2) ^ E * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  | monomial d a =>
    refine ⟨a + d, fun x => ?_⟩
    rw [eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) a))
      (Nat.pow_le_pow_left (by omega) d)

theorem time_bound {input : Word → A} {cap : Word → ℕ} {test : A → ℕ → Bool}
    (hi : Poly input) (hc : Poly cap) (ht : Poly (fun x : A × ℕ => test x.1 x.2)) (b : ℕ) :
    ∃ C : ℕ, ∀ (n q : ℕ) (w : Word), 1 ≤ n →
      w.length ≤ (n + 1) ^ b → stateSize (seed input cap w) ≤ (n + 1) ^ b →
      cap w ≤ 2 ^ q → time hi hc ht w ≤ 2 ^ q * (n + 1) ^ C := by
  let body := bodyProgram ht
  let P : ℕ[X] := (seedProgram hi hc).time + C 2 * X + C 2 + body.time + C 2 * body.sizeBound + C 3
  obtain ⟨e, bound⟩ := poly_power P
  refine ⟨(b + 2) * e + 1, fun n q w positive inputSize stateSizeBound capBound => ?_⟩
  let size := (n + 1) ^ b
  have one : 1 ≤ size := Nat.one_le_pow _ _ (by omega)
  have seedSize : (enc (seed input cap w)).length ≤ size :=
    (state_length (input w) (cap w) 0 false (Nat.zero_le _)).trans stateSizeBound
  have bigger : size + 2 ≤ (n + 1) ^ (b + 2) := by
    rw [pow_add]
    have four : 4 ≤ (n + 1) ^ 2 := by
      have inequality : 2 ≤ n + 1 := by omega
      exact Nat.pow_le_pow_left inequality 2
    calc
      _ ≤ size * 4 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ four
  have polyDom : P.eval size ≤ (n + 1) ^ ((b + 2) * e) := by
    rw [pow_mul]
    exact (bound size).trans (Nat.pow_le_pow_left bigger _)
  have steps : time hi hc ht w ≤ (cap w + 1) * P.eval size := by
    have initial := polynomial_eval_mono (seedProgram hi hc).time (show w.length ≤ size from inputSize)
    have once := polynomial_eval_mono body.time (show stateSize (seed input cap w) ≤ size from stateSizeBound)
    have after := polynomial_eval_mono body.sizeBound (show stateSize (seed input cap w) ≤ size from stateSizeBound)
    have pass : body.passTime (stateSize (seed input cap w)) ≤
        body.time.eval size + 2 * body.sizeBound.eval size + 3 := by
      unfold PolyProgram.passTime
      omega
    have pre : (seedProgram hi hc).time.eval w.length + (2 * (enc (seed input cap w)).length + 2) ≤
        (seedProgram hi hc).time.eval size + (2 * size + 2) := by omega
    calc
      _ ≤ ((seedProgram hi hc).time.eval size + (2 * size + 2)) +
          (cap w + 1) * (body.time.eval size + 2 * body.sizeBound.eval size + 3) :=
        Nat.add_le_add pre (Nat.mul_le_mul_left _ pass)
      _ ≤ _ := by
        let a := (seedProgram hi hc).time.eval size + (2 * size + 2)
        let b := body.time.eval size + 2 * body.sizeBound.eval size + 3
        have peval : P.eval size = a + b := by
          simp only [P, a, b, eval_add, eval_mul, eval_C, eval_X]
          omega
        have positive : 1 ≤ cap w + 1 := by omega
        have preExtra : a ≤ (cap w + 1) * a := by
          simpa only [one_mul] using Nat.mul_le_mul_right a positive
        change a + (cap w + 1) * b ≤ _
        calc
          _ ≤ (cap w + 1) * a + (cap w + 1) * b := Nat.add_le_add_right preExtra _
          _ = (cap w + 1) * (a + b) := (Nat.mul_add _ _ _).symm
          _ = _ := congrArg ((cap w + 1) * ·) peval.symm
  calc
    _ ≤ (cap w + 1) * (n + 1) ^ ((b + 2) * e) := steps.trans (Nat.mul_le_mul_left _ polyDom)
    _ ≤ (2 ^ q * (n + 1)) * (n + 1) ^ ((b + 2) * e) := by
      apply Nat.mul_le_mul_right
      have p : 0 < 2 ^ q := Nat.two_pow_pos _
      calc
        _ ≤ 2 ^ q * 2 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [pow_succ, mul_assoc, mul_comm (n + 1)]

end RSGPaper.SearchBound

end

section

set_option autoImplicit false

namespace RSGPaper.ChartBudget

open RSGRecognition
open ChartNumericInput
open EIGNumericRuntime
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary

theorem slots_bound (d r : ℕ) : slots d r ≤ 6 * ((d + 1) ^ 2 * r ^ 2) := by
  unfold slots
  split
  · exact Nat.zero_le _
  · rename_i nonzero
    dsimp
    let m := (d + 1) * r
    have one_r : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr nonzero
    have d_le : d + 1 ≤ m := by simpa [m] using Nat.mul_le_mul_left (d + 1) one_r
    have one_m : 1 ≤ m := by omega
    have sq : m ^ 2 = (d + 1) ^ 2 * r ^ 2 := mul_pow _ _ _
    have d2 : d * d ≤ m ^ 2 := by
      rw [← pow_two d]
      exact Nat.pow_le_pow_left (by omega) 2
    have m2 : m + 1 ≤ 2 * m ^ 2 := by
      have one : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ one_m
      have dim : m ≤ m ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul_left m one_m
      omega
    have rest := ChartTime.candidate_bits d r one_r
    change (2 * d + 1) * m * r + m ≤ _ at rest
    change d * d + (m + 1) + (2 * d + 1) * m * r + m ≤ _
    omega

@[fun_prop] theorem inputSlots_poly : Poly inputSlots := by
  unfold inputSlots slots
  fun_prop

theorem dimension_bounds (w : RSGRecognition.Word) :
    d (read w) ≤ w.length ∧ r (read w) ≤ w.length := by
  let chart := (ChartParser.split w).2
  have chartBound : chart.length ≤ w.length := by
    simp only [chart, ChartParser.split, ChartParser.payload, List.length_drop]
    omega
  have payloadBound : (ChartParser.payload chart).length ≤ chart.length := by
    simp only [ChartParser.payload, List.length_drop]
    omega
  exact ⟨List.findIdx_le_length.trans chartBound,
    List.findIdx_le_length.trans (payloadBound.trans chartBound)⟩

theorem inputSlots_bound (w : RSGRecognition.Word) : inputSlots w ≤ 6 * (w.length + 1) ^ 4 := by
  obtain ⟨hd,hr⟩ := dimension_bounds w
  have left : (d (read w) + 1) ^ 2 ≤ (w.length + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ hd) 2
  have right : (r (read w)) ^ 2 ≤ (w.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc
    _ ≤ 6 * ((d (read w) + 1) ^ 2 * (r (read w)) ^ 2) := slots_bound _ _
    _ ≤ 6 * ((w.length + 1) ^ 2 * (w.length + 1) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul left right)
    _ = _ := by rw [← pow_add]

def slotFuel (w : RSGRecognition.Word) : RSGRecognition.Word := scaleTwo 3 (budgetPower 4 (false :: w))

@[fun_prop] theorem slotFuel_poly : Poly slotFuel := by unfold slotFuel; fun_prop

theorem slotFuel_size (w : RSGRecognition.Word) : (slotFuel w).length = 8 * (w.length + 1) ^ 4 := by
  simp [slotFuel, scaleTwo_length, budgetPower_length]

@[fun_prop] theorem cap_poly : Poly cap := by
  have ranges : Poly (fun w => List.range (inputSlots w)) :=
    range_poly slotFuel_poly inputSlots_poly (fun w => by rw [slotFuel_size]; have := inputSlots_bound w; omega)
  have zeros : Poly (fun w => (List.range (inputSlots w)).map fun _ => false) :=
    Poly.list_map (f := fun _ _ => false) (OAI.MetricKMedian.Binary.Automatic.Poly.const false) ranges
  exact powerOfTwo_poly.comp zeros

theorem cap_power (w : RSGRecognition.Word) : cap w = 2 ^ inputSlots w := by
  simp [cap, powerOfTwo_value]

theorem cap_bits (w : RSGRecognition.Word) : (cap w).bits.length = inputSlots w + 1 := by
  have nonzero : cap w ≠ 0 := by rw [cap_power]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
  have length := widthFuel_length (cap w)
  rw [widthFuel, if_neg nonzero, EIGFormulaData.width, cap_power, Nat.log2_two_pow] at length
  simpa only [cap_power] using length

theorem cap_correct {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) :
    cap (chartInstanceWord G adj ch) ≤ 2 ^ (6 * ((ch.d + 1) ^ 2 * ch.r ^ 2)) := by
  rw [cap_power]
  apply Nat.pow_le_pow_right (by decide)
  simpa [inputSlots, d, r, ChartNumericInput.read, ChartParser.parse_correct] using slots_bound ch.d ch.r

theorem chart_length_bound {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
    (ch : BinaryChart (Fin n)) (positive : 1 ≤ n) :
    (chartInstanceWord G adj ch).length ≤ (n + 1) ^ 5 := by
  have dim : ch.d + ch.r ≤ n := Nat.lt_two_pow_self.le.trans_eq (ChartTime.chart_card ch).symm
  rw [input_length]
  calc
    _ ≤ 5 * (n + 1) ^ 2 := by
      have product : n * (ch.d + ch.r) ≤ n * n := Nat.mul_le_mul_left n dim
      nlinarith
    _ ≤ (n + 1) ^ 2 * (n + 1) ^ 3 := by
      rw [mul_comm 5]
      have eight : 8 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega : 2 ≤ n + 1) 3
      exact Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [← pow_add]

end RSGPaper.ChartBudget

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.ChartSearchMachine

open RSGRecognition
open ChartNumericInput
open ChartBudget
open SearchBound
open TimedMachine
open TimedSearch
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary

private noncomputable def inputProgram :
    PolyProgram id (enc : Input → RSGRecognition.Word) ChartNumericInput.read :=
  BooleanLists.packProgram.comp read_poly.program

theorem seed_bound : ∃ b : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
    (ch : BinaryChart (Fin n)) (positive : 1 ≤ n),
    let w := chartInstanceWord G adj ch
    w.length ≤ (n + 1) ^ b ∧ stateSize (seed ChartNumericInput.read cap w) ≤ (n + 1) ^ b := by
  obtain ⟨E, poly⟩ := poly_power inputProgram.sizeBound
  let B := max (7 * E) 27
  refine ⟨B + 4, fun {n} G adj ch positive => ?_⟩
  dsimp only
  let w := chartInstanceWord G adj ch
  let x := n + 1
  have x2 : 2 ≤ x := by dsimp [x]; omega
  have x1 : 1 ≤ x := by omega
  have size : w.length ≤ x ^ 5 := chart_length_bound G adj ch positive
  have power (a b : ℕ) (le : a ≤ b) : x ^ a ≤ x ^ b :=
    Nat.pow_le_pow_right (by omega) le
  have input : w.length + 2 ≤ x ^ 7 := by
    have four : 4 ≤ x ^ 2 := Nat.pow_le_pow_left x2 2
    have one : 1 ≤ x ^ 5 := Nat.one_le_pow _ _ x1
    calc
      _ ≤ x ^ 5 * 4 := by omega
      _ ≤ x ^ 5 * x ^ 2 := Nat.mul_le_mul_left _ four
      _ = _ := by rw [← pow_add]
  have encoded : (enc (ChartNumericInput.read w)).length ≤ x ^ (7 * E) := by
    rw [pow_mul]
    exact (inputProgram.length_bound w).trans ((poly w.length).trans (Nat.pow_le_pow_left input E))
  have width : (cap w).bits.length ≤ x ^ 27 := by
    have word : w.length + 1 ≤ x ^ 6 := by
      have one : 1 ≤ x ^ 5 := Nat.one_le_pow _ _ x1
      calc
        _ ≤ x ^ 5 * 2 := by omega
        _ ≤ x ^ 5 * x := Nat.mul_le_mul_left _ x2
        _ = _ := (pow_succ x 5).symm
    have candidate : inputSlots w ≤ 6 * x ^ 24 := by
      calc
        _ ≤ 6 * (w.length + 1) ^ 4 := inputSlots_bound w
        _ ≤ 6 * (x ^ 6) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left word 4)
        _ = _ := by rw [← pow_mul]
    have one : 1 ≤ x ^ 24 := Nat.one_le_pow _ _ x1
    rw [cap_bits]
    calc
      _ ≤ 8 * x ^ 24 := by omega
      _ ≤ x ^ 3 * x ^ 24 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left x2 3)
      _ = _ := by rw [← pow_add]
  have before : stateSize (seed ChartNumericInput.read cap w) ≤ 10 * x ^ B := by
    have first := encoded.trans (power (7 * E) B (le_max_left _ _))
    have second := width.trans (power 27 B (le_max_right _ _))
    have one : 1 ≤ x ^ B := Nat.one_le_pow _ _ x1
    change 2 * (enc (ChartNumericInput.read w)).length + 4 * (cap w).bits.length + 4 ≤ _
    calc
      _ ≤ 2 * x ^ B + 4 * x ^ B + 4 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 first) (Nat.mul_le_mul_left 4 second)) _
      _ ≤ _ := by omega
  have enough : 10 * x ^ B ≤ x ^ (B + 4) := by
    rw [pow_add, mul_comm]
    have sixteen : 16 ≤ x ^ 4 := Nat.pow_le_pow_left x2 4
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨size.trans (power _ _ ?_), before.trans enough⟩
  have := le_max_right (7 * E) 27
  omega

theorem from_checker (k : IndexKind) {test : Input → ℕ → Bool}
    (ht : Poly (fun x : Input × ℕ => test x.1 x.2))
    (correct : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)),
      G.Connected → 2 ≤ n →
      ((∃ i < cap (chartInstanceWord G adj ch), test (ChartNumericInput.read (chartInstanceWord G adj ch)) i = true) ↔
      ∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ ∀ a, InChart ch (σ a).val)) :
    ∃ (C : ℕ) (M : Turing.TM2ComputableAux Bool Bool) (dec : RSGRecognition.Word → Bool),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)),
        G.Connected → 2 ≤ n →
          (dec (chartInstanceWord G adj ch) = true ↔
            ∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ ∀ a, InChart ch (σ a).val) ∧
          RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch)
            ((2 : ℝ) ^ (C * ((ch.d + 1) ^ 2 * ch.r ^ 2)) * ((n : ℝ) + 1) ^ C) := by
  obtain ⟨b, bounds⟩ := seed_bound
  obtain ⟨K, run⟩ := time_bound read_poly cap_poly ht b
  let C := max 6 K
  let machine := SearchBound.program read_poly cap_poly ht
  refine ⟨C, aux machine, decideSearch ChartNumericInput.read cap test, ?_⟩
  intro n G adj ch connected enough
  let w := chartInstanceWord G adj ch
  have atLeast : 1 ≤ n := by omega
  obtain ⟨len, space⟩ := bounds G adj ch atLeast
  refine ⟨(decide_iff ChartNumericInput.read cap test w).trans (correct n G adj ch connected enough), ?_⟩
  apply ChartTime.monotone (runsWithin machine w)
  have before := run n (6 * ((ch.d + 1) ^ 2 * ch.r ^ 2)) w atLeast len space (cap_correct G adj ch)
  have bigger : 2 ^ (6 * ((ch.d + 1) ^ 2 * ch.r ^ 2)) * (n + 1) ^ K ≤
      2 ^ (C * ((ch.d + 1) ^ 2 * ch.r ^ 2)) * (n + 1) ^ C := by
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  exact_mod_cast before.trans bigger

end RSGPaper.ChartSearchMachine

end

open RSGRecognition RSGPaper in
theorem solution (k : IndexKind) (hk : k ≠ IndexKind.vertex) :
    ∃ (C : ℕ) (M : Turing.TM2ComputableAux Bool Bool) (dec : Word → Bool),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)),
        G.Connected → 2 ≤ n →
          (dec (chartInstanceWord G adj ch) = true ↔
            ∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ ∀ a, InChart ch (σ a).val) ∧
          RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch)
            ((2 : ℝ) ^ (C * ((ch.d + 1) ^ 2 * ch.r ^ 2)) * ((n : ℝ) + 1) ^ C) := by
  have decide_kind (full : Bool) := ChartSearchMachine.from_checker (ChartCheckerCorrect.kind full)
    (chart_checker_polytime full) (by
      intro n G adj ch connected large
      constructor
      · rintro ⟨mask,_,accepted⟩
        exact chart_checker_sound full n G adj ch connected large mask accepted
      · exact chart_checker_complete full n G adj ch connected large)
  cases k with
  | vertex => exact (hk rfl).elim
  | edge => exact decide_kind false
  | full => exact decide_kind true
