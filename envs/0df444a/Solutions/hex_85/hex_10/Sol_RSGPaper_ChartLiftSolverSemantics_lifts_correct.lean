-- Prove2me | solution 1 for RSGPaper.ChartLiftSolverSemantics.lifts_correct
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T07:22:31.312598+00:00
-- url     : https://prove2.me/submissions/49c92f16-0a08-4eab-b921-5537c1f8c985

import Definitions.hex_74.hex_e2.Def_rsg_paper_chart_semantics
import Definitions.hex_9f.hex_fc.Def_rsg_paper_chart_lift_rows
import Theorems.hex_1c.hex_f7.Thm_RSGPaper_ChartLiftSolverSemantics_solve_rows
import Theorems.hex_de.hex_01.Thm_RSGPaper_ChartLiftSolverSemantics_rows_are_conditions
import Mathlib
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
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

def address (n : ℕ) (bits : Fin n → Bool) : Fin (2 ^ n) := ⟨number n bits, number_lt n bits⟩

def equiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := address n
  invFun i := bitsOf n i.val
  left_inv a := number_injective n (number_bitsOf n (number n a) (number_lt n a))
  right_inv i := Fin.ext (number_bitsOf n i.val i.isLt)

end RSGPaper.EIGBinaryAddress

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime

theorem powerOfTwo_value (digits : List Bool) : powerOfTwo digits = 2 ^ digits.length := by
  induction digits with
  | nil => decide
  | cons b xs ih =>
    change Word.value (false :: (xs.map (fun _ => false) ++ [true])) = 2 ^ (xs.length + 1)
    rw [Word.value_cons, ← powerOfTwo, ih, Nat.pow_succ]
    simp [Nat.mul_comm]

theorem boundedRange_eq (fuel : List Bool) {n : ℕ} (enough : n ≤ fuel.length) :
    boundedRange fuel n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left enough]

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericBits

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime
open EIGBinaryAddress
open EIGSiteChecks

theorem bitsOf_testBit (n x : ℕ) (i : Fin n) : EIGBinaryAddress.bitsOf n x i = x.testBit i.val := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [EIGBinaryAddress.bitsOf]
    · rw [show (j.succ : Fin (n + 1)).val = j.val + 1 from rfl, Nat.testBit_succ]
      exact ih (x / 2) j

theorem number_testBit (n : ℕ) (xs : Fin n → Bool) (i : Fin n) : (number n xs).testBit i.val = xs i := by
  have inv := congrFun ((equiv n).symm_apply_apply xs) i
  change EIGBinaryAddress.bitsOf n (number n xs) i = _ at inv
  rwa [bitsOf_testBit] at inv

theorem number_xor (n : ℕ) (a b : Fin n → Bool) : number n (fun i => a i ^^ b i) = (number n a ^^^ number n b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases below : i < n
  · let j : Fin n := ⟨i, below⟩
    change (number n _).testBit j.val = ((number n a).testBit j.val ^^ (number n b).testBit j.val)
    rw [number_testBit, number_testBit, number_testBit]
  · have small (bits : Fin n → Bool) : number n bits < 2 ^ i :=
      (number_lt n bits).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt below))
    rw [Nat.testBit_lt_two_pow (small _), Nat.testBit_lt_two_pow (small a), Nat.testBit_lt_two_pow (small b)]
    rfl

end RSGPaper.EIGNumericBits

end

section

set_option autoImplicit false

namespace RSGPaper.ChartTransporters

open RSGRecognition

section Relation

variable {A : Type} [AddCommGroup A] [Module (ZMod 2) A]

theorem between_iff_mem {P Q : A → Prop} {base : A} (known : Between P Q base) (a : A) :
    Between P Q a ↔ a + base ∈ stabilizer Q := by
  change Between P Q a ↔ Between Q Q (a + base)
  constructor
  · intro h x
    have eq : (x + base) + a = x + (a + base) := by abel
    rw [← eq]
    have hx := known (x + base)
    rw [add_cancel_right] at hx
    exact hx.symm.trans (h (x + base))
  · intro h x
    have eq : (x + base) + (a + base) = x + a := by
      calc
        _ = (x + a) + base + base := by abel
        _ = _ := add_cancel_right _ _
    exact (known x).trans (eq ▸ h (x + base))

theorem between_iff_linear {P Q : A → Prop} {base : A} (known : Between P Q base) (a : A) :
    Between P Q a ↔ ∀ ℓ ∈ (stabilizer Q).dualAnnihilator, ℓ a = ℓ base := by
  refine (between_iff_mem known a).trans <|
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (stabilizer Q) (a + base)).symm.trans ?_
  have binary : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
  simp only [map_add, binary]

end Relation

variable {d r : ℕ}

theorem graph_iff {V : Type} (G : SimpleGraph V) (ch : BinaryChart V) (a : Pos ch.d) (f : Profile ch.d ch.r) :
    perm ch a f ∈ GraphAut G ↔ ∀ p q, Between (adjacentAt G ch p q) (adjacentAt G ch (p + a) (q + a)) (f p, f q) := by
  have atCoordinate (p : Pos ch.d) (u : Lab ch.r) :
      perm ch a f (ch.coord.symm (p, u)) = ch.coord.symm (p + a, u + f p) := by
    apply ch.coord.injective
    simp
  constructor
  · intro h p q uv
    have rel := h (ch.coord.symm (p, uv.1)) (ch.coord.symm (q, uv.2))
    rw [atCoordinate, atCoordinate] at rel
    exact rel.symm
  · intro all x y
    let p := ch.coord x
    let q := ch.coord y
    have rel := all p.1 q.1 (p.2, q.2)
    change G.Adj (ch.coord.symm p) (ch.coord.symm q) ↔
      G.Adj (ch.coord.symm (p.1 + a, p.2 + f p.1)) (ch.coord.symm (q.1 + a, q.2 + f q.1)) at rel
    rw [← atCoordinate, ← atCoordinate] at rel
    simpa [p, q] using rel.symm

theorem graph_iff_linear {V : Type} (G : SimpleGraph V) (ch : BinaryChart V) (a : Pos ch.d)
    (f : Profile ch.d ch.r) (base : Pos ch.d → Pos ch.d → Lab ch.r × Lab ch.r)
    (compatible : ∀ p q, Between (adjacentAt G ch p q)
      (adjacentAt G ch (p + a) (q + a)) (base p q)) :
    perm ch a f ∈ GraphAut G ↔ ∀ p q,
      ∀ ℓ ∈ (stabilizer (adjacentAt G ch (p + a) (q + a))).dualAnnihilator,
        ℓ (f p, f q) = ℓ (base p q) := by
  rw [graph_iff]
  simp only [between_iff_linear (compatible _ _)]

end RSGPaper.ChartTransporters

end

section

set_option autoImplicit false

namespace RSGPaper.ChartActions

open RSGRecognition
open ChartTransporters

variable {V : Type} (ch : BinaryChart V)

theorem perm_inj {a b : Pos ch.d} {f g : Profile ch.d ch.r} (eq : perm ch a f = perm ch b g) :
    a = b ∧ f = g := by
  have all (p : Pos ch.d) :
      (p + a, f p) = (p + b, g p) := by
    have h := congrArg (fun v : Equiv.Perm V => ch.coord (v (ch.coord.symm (p, 0)))) eq
    simpa only [coords, Equiv.apply_symm_apply, zero_add] using h
  refine ⟨?_, funext (fun p => congrArg Prod.snd (all p))⟩
  have h := congrArg Prod.fst (all 0)
  simpa only [zero_add] using h

end RSGPaper.ChartActions

end

section

set_option autoImplicit false

namespace RSGPaper.ChartParser

open RSGRecognition
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_drop_poly parser_take_poly)

theorem coordinate_correct {n : ℕ} (rows : Fin n → Word) (width : ℕ) (uniform : ∀ i, (rows i).length = width)
    (i : Fin n) :
    coordinate (List.ofFn rows).flatten width i.val = rows i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [coordinate, List.ofFn_succ, List.flatten_cons, Fin.val_zero, Nat.zero_mul, List.drop_zero]
      rw [← uniform 0, List.take_left]
    · have eq : (j.val + 1) * width = width + j.val * width := by rw [Nat.add_mul, one_mul, add_comm]
      simp only [coordinate, List.ofFn_succ, List.flatten_cons, Fin.val_succ, eq, Nat.add_comm width]
      have drop (a b : Word) (z : ℕ) : (a ++ b).drop (z + a.length) = b.drop z := by
        rw [Nat.add_comm, ← List.drop_drop, List.drop_left]
      rw [← uniform 0, drop, uniform 0]
      exact ih (fun k => rows k.succ) (fun k => uniform k.succ) j

end RSGPaper.ChartParser

end

section

set_option autoImplicit false

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open ChartParser
open EIGNumericRuntime
open ChartTransporters
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

theorem vertices_correct : vertices data = List.range n := by
  unfold vertices
  have count : order data = n := by simp [order, read, parse_correct]
  rw [count]
  exact boundedRange_eq _ (order_le_length G isAdj ch)

private theorem power_width (w : RSGRecognition.Word) (a : ℕ) (fit : a ≤ w.length) :
    powerPrefix w a = 2 ^ a := by
  simp [powerPrefix, powerOfTwo_value, Nat.min_eq_left fit]

theorem positions_correct : positions data = List.range (2 ^ ch.d) := by
  have count : d data = ch.d := by simp [d, read, parse_correct]
  have below : 2 ^ ch.d ≤ n := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right ch.d ch.r)).trans_eq
      (ChartTime.chart_card ch).symm
  have width : ch.d ≤ (fuel data).length := Nat.lt_two_pow_self.le.trans (below.trans (order_le_length G isAdj ch))
  rw [positions, count, power_width _ _ width]
  exact boundedRange_eq _ (below.trans (order_le_length G isAdj ch))

theorem labels_correct : labels data = List.range (2 ^ ch.r) := by
  have count : r data = ch.r := by simp [r, read, parse_correct]
  have below : 2 ^ ch.r ≤ n := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left ch.r ch.d)).trans_eq
      (ChartTime.chart_card ch).symm
  have width : ch.r ≤ (fuel data).length := Nat.lt_two_pow_self.le.trans (below.trans (order_le_length G isAdj ch))
  rw [labels, count, power_width _ _ width]
  exact boundedRange_eq _ (below.trans (order_le_length G isAdj ch))

theorem coordinates_correct (v : Fin n) :
    coordinateWord data v.val = RSGPaper.bitsOf (ch.coord v).1 ++ RSGPaper.bitsOf (ch.coord v).2 := by
  unfold coordinateWord chart d r read
  rw [parse_correct]
  exact coordinate_correct _ _ (by intro j; simp [RSGPaper.bitsOf]) v

private theorem value_ofFn (s : ℕ) (bits : Fin s → Bool) : Word.value (List.ofFn bits) = EIGBinaryAddress.number s bits := by
  induction s with
  | zero => rfl
  | succ s ih => rw [List.ofFn_succ, Word.value_cons, EIGBinaryAddress.number, ih]

theorem code_correct (v : Fin n) :
    code data v.val = (vectorCode (ch.coord v).1, vectorCode (ch.coord v).2) := by
  have count : d data = ch.d := by simp [d, read, parse_correct]
  unfold code
  dsimp only
  rw [coordinates_correct, count]
  let left := RSGPaper.bitsOf (ch.coord v).1
  let right := RSGPaper.bitsOf (ch.coord v).2
  have width : left.length = ch.d := by simp [left, RSGPaper.bitsOf]
  have take : (left ++ right).take ch.d = left := by
    simpa only [width] using (show (left ++ right).take left.length = left by rw [List.take_left])
  have drop : (left ++ right).drop ch.d = right := by
    simpa only [width] using (show (left ++ right).drop left.length = right by rw [List.drop_left])
  change (Word.value ((left ++ right).take ch.d), Word.value ((left ++ right).drop ch.d)) = _
  rw [take, drop]
  simp only [left, right, RSGPaper.bitsOf, value_ofFn, vectorCode]

theorem adj_correct (u v : Fin n) : adj data u.val v.val = @decide (G.Adj u v) (isAdj u v) := by
  let rows (j : Fin n) := List.ofFn fun k : Fin n => @decide (G.Adj j k) (isAdj j k)
  have row := coordinate_correct rows n (by intro j; simp [rows]) u
  have atV := congrArg (fun words : RSGRecognition.Word => words[v.val]?.getD false) row
  simp only [coordinate, List.getElem?_take, v.isLt, if_true, List.getElem?_drop] at atV
  simpa [adj, entry, graph, order, read, parse_correct, rows, Nat.add_comm] using atV

theorem vectorCode_add {s : ℕ} (u v : Fin s → ZMod 2) :
    vectorCode (u + v) = (vectorCode u ^^^ vectorCode v) := by
  rw [vectorCode, vectorCode, vectorCode, ← EIGNumericBits.number_xor]
  apply congrArg (EIGBinaryAddress.number s)
  funext j
  have xor : ∀ a b : ZMod 2, decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by decide
  exact xor _ _

theorem vertex_correct (p : Pos ch.d) (a : Lab ch.r) :
    vertex data (vectorCode p) (vectorCode a) = (ch.coord.symm (p,a)).val := by
  let v := ch.coord.symm (p,a)
  let test (i : ℕ) := decide ((code data i).1 = vectorCode p) && decide ((code data i).2 = vectorCode a)
  have recognizes (u : Fin n) : test u.val = true ↔ u = v := by
    simp only [test, code_correct, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨pos, label⟩
      apply ch.coord.injective
      rw [show ch.coord v = (p,a) from ch.coord.apply_symm_apply _]
      exact Prod.ext (vectorCode_injective ch.d pos) (vectorCode_injective ch.r label)
    · rintro rfl
      simp [v]
  change (vertices data).findIdx test = v.val
  rw [vertices_correct]
  apply (List.findIdx_eq (by simpa using v.isLt)).mpr
  constructor
  · simpa only [List.getElem_range] using (recognizes v).mpr rfl
  · intro i hi
    simp only [List.getElem_range]
    have below := hi.trans v.isLt
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (Nat.ne_of_lt hi) (congrArg Fin.val ((recognizes ⟨i, below⟩).mp yes))

theorem relation_correct (p q : Pos ch.d) (u v : Lab ch.r) :
    relation data (vectorCode p) (vectorCode q) (vectorCode u) (vectorCode v) =
      @decide (adjacentAt G ch p q (u,v)) (isAdj _ _) := by
  rw [relation, vertex_correct, vertex_correct]
  exact adj_correct G isAdj ch _ _

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.NumericTransporters

open RSGRecognition
open ChartNumericInput
open ChartTransporters
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic

theorem baseOffset_between (s : Slot) (found : known s = true) : between s (baseOffset s) = true := by
  have index : baseIndex s < (offsets s.1).length := of_decide_eq_true found
  unfold baseOffset
  rw [List.getElem?_eq_getElem index]
  exact List.findIdx_getElem (w := index)

theorem baseOffset_mem (s : Slot) (found : known s = true) : baseOffset s ∈ offsets s.1 := by
  have index : baseIndex s < (offsets s.1).length := of_decide_eq_true found
  unfold baseOffset
  rw [List.getElem?_eq_getElem index]
  exact List.getElem_mem index

theorem known_iff (s : Slot) : known s = true ↔ ∃ offset ∈ offsets s.1, between s offset = true := by
  unfold known baseIndex
  rw [decide_eq_true_eq, List.findIdx_lt_length]

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

theorem offsets_list : offsets data = (List.range (2 ^ ch.r)).product (List.range (2 ^ ch.r)) := by
  simp [offsets, labels_correct]

theorem pair_encoded (o : Offset) (inside : o ∈ offsets data) :
    ∃ u v : Lab ch.r, o = (vectorCode u, vectorCode v) := by
  rcases o with ⟨x,y⟩
  have range : (x,y) ∈ (List.range (2 ^ ch.r)) ×ˢ (List.range (2 ^ ch.r)) := by
    rw [offsets_list] at inside
    exact inside
  obtain ⟨first, second⟩ := List.mem_product.mp range
  obtain ⟨u, uEq⟩ := vectorCode_exists (List.mem_range.mp first)
  obtain ⟨v, vEq⟩ := vectorCode_exists (List.mem_range.mp second)
  exact ⟨u,v,Prod.ext uEq.symm vEq.symm⟩

theorem encoded_mem (u v : Lab ch.r) : (vectorCode u, vectorCode v) ∈ offsets data := by
  rw [offsets_list]
  exact List.mem_product.mpr ⟨List.mem_range.mpr (vectorCode_lt _), List.mem_range.mpr (vectorCode_lt _)⟩

theorem all_offsets (test : Offset → Bool) :
    (offsets data).all test = true ↔ ∀ u v : Lab ch.r, test (vectorCode u, vectorCode v) = true := by
  rw [List.all_eq_true]
  refine ⟨fun law u v => law _ (encoded_mem G isAdj ch u v), ?_⟩
  intro law o member
  obtain ⟨u,v,rfl⟩ := pair_encoded G isAdj ch o member
  exact law u v

private theorem decide_equality {a b : Prop} [Decidable a] [Decidable b] :
    (decide a == decide b) = true ↔ (a ↔ b) := by
  by_cases a <;> by_cases b <;> simp_all

theorem between_correct (a p q : Pos ch.d) (u v : Lab ch.r) :
    between (data, vectorCode p, vectorCode q, vectorCode a) (vectorCode u, vectorCode v) = true ↔
      Between (adjacentAt G ch p q) (adjacentAt G ch (p+a) (q+a)) (u,v) := by
  unfold between Between
  rw [all_offsets]
  have displayed (x y : Lab ch.r) :
      compares (data, vectorCode p, vectorCode q, vectorCode a) (vectorCode u, vectorCode v)
        (vectorCode x, vectorCode y) = true ↔
        (adjacentAt G ch p q (x,y) ↔ adjacentAt G ch (p+a) (q+a) (x+u,y+v)) := by
    simp only [compares, ← vectorCode_add, relation_correct]
    exact @decide_equality _ _ (isAdj _ _) (isAdj _ _)
  constructor
  · rintro law ⟨x,y⟩
    exact (displayed x y).mp (law x y)
  · intro law x y
    exact (displayed x y).mpr (law (x,y))

theorem known_correct (a p q : Pos ch.d) :
    known (data, vectorCode p, vectorCode q, vectorCode a) = true ↔
      ∃ (u v : Lab ch.r), Between (adjacentAt G ch p q) (adjacentAt G ch (p+a) (q+a)) (u,v) := by
  rw [known_iff]
  constructor
  · rintro ⟨offset, inside, between⟩
    obtain ⟨u,v,rfl⟩ := pair_encoded G isAdj ch offset inside
    exact ⟨u,v,(between_correct G isAdj ch a p q u v).mp between⟩
  · rintro ⟨u,v,between⟩
    exact ⟨(vectorCode u, vectorCode v), encoded_mem G isAdj ch u v,
      (between_correct G isAdj ch a p q u v).mpr between⟩

theorem first_correct (a p q : Pos ch.d)
    (found : known (data, vectorCode p, vectorCode q, vectorCode a) = true) :
    ∃ (u v : Lab ch.r),
      baseOffset (data, vectorCode p, vectorCode q, vectorCode a) = (vectorCode u, vectorCode v) ∧
      Between (adjacentAt G ch p q) (adjacentAt G ch (p+a) (q+a)) (u,v) := by
  let slot : Slot := (data, vectorCode p, vectorCode q, vectorCode a)
  have inside : baseOffset slot ∈ offsets data := baseOffset_mem slot found
  obtain ⟨u,v,code⟩ := pair_encoded G isAdj ch (baseOffset slot) inside
  have accepts : between slot (baseOffset slot) = true := baseOffset_between slot found
  rw [code] at accepts
  exact ⟨u,v,code,(between_correct G isAdj ch a p q u v).mp accepts⟩

end Correct

end RSGPaper.NumericTransporters

end

section

set_option autoImplicit false

namespace RSGPaper.ChartLiftFamilies

open RSGRecognition
open ChartTransporters
open ChartActions

variable {V : Type} (ch : BinaryChart V)

theorem mem_support {D : Submodule (ZMod 2) (Profiles ch)} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (a : Pos ch.d) (f : Profiles ch) :
    perm ch a f ∈ support ch D lift laws ↔ f + lift a ∈ D := by
  constructor
  · rintro ⟨b,g,same,gg⟩
    obtain ⟨rfl, rfl⟩ := perm_inj ch same
    exact gg
  · exact fun h => ⟨a,f,rfl,h⟩

theorem lifts_mem {D : Submodule (ZMod 2) (Profiles ch)} {lift : Pos ch.d → Profiles ch}
    (laws : Closed ch D lift) (a : Pos ch.d) : perm ch a (lift a) ∈ support ch D lift laws := by
  rw [mem_support, add_self]
  exact D.zero_mem

theorem support_automorphisms (G : SimpleGraph V) {D : Submodule (ZMod 2) (Profiles ch)}
    {lift : Pos ch.d → Profiles ch} (laws : Closed ch D lift)
    (allowed_pure : ∀ f ∈ D, perm ch 0 f ∈ GraphAut G)
    (allowed_lift : ∀ a, perm ch a (lift a) ∈ GraphAut G) :
    support ch D lift laws ≤ GraphAut G := by
  rintro _ ⟨a,f,rfl,difference⟩
  have pure := allowed_pure _ difference
  have p := (GraphAut G).mul_mem (allowed_lift a) (allowed_pure _ difference)
  rw [comp, add_zero] at p
  have z : shiftProfile ch 0 (lift a) = lift a := by funext x; simp [shiftProfile]
  rw [z, add_cancel_right] at p
  exact p

end RSGPaper.ChartLiftFamilies

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.ChartEquationIndex

open RSGRecognition
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartPackedEquations
open NumericTransporters (Offset pair_encoded encoded_mem)

theorem product_mem_iff {A B : Type} {a : A} {b : B} {as : List A} {bs : List B} :
    (a,b) ∈ as.product bs ↔ a ∈ as ∧ b ∈ bs := List.mem_product

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask

theorem site_mem (p : Pos ch.d) : vectorCode p ∈ positions data := by
  rw [positions_correct]
  exact List.mem_range.mpr (vectorCode_lt p)

theorem site_decode (a : ℕ) (mem : a ∈ positions data) :
    ∃ p : Pos ch.d, a = vectorCode p := by
  rw [positions_correct] at mem
  obtain ⟨p, eq⟩ := vectorCode_exists (List.mem_range.mp mem)
  exact ⟨p,eq.symm⟩

end Valid

end RSGPaper.ChartEquationIndex

end

section

set_option autoImplicit false

namespace RSGPaper.ChartLayout

open EIGAmbientLabel (Bit Bits)

def tripleIndex (a b c : ℕ) : (Fin a × Fin b × Fin c) ≃ Fin (a * b * c) :=
  (Equiv.prodAssoc (Fin a) (Fin b) (Fin c)).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin c))).trans finProdFinEquiv)

theorem triple_value {a b c : ℕ} (i : Fin a) (j : Fin b) (k : Fin c) :
    (tripleIndex a b c (i,j,k)).val = (i.val * b + j.val) * c + k.val := by
  change k.val + c * (j.val + b * i.val) = _
  ring

abbrev Lift (s r : ℕ) := Fin s × Fin s × Fin r
abbrev Closure (s m : ℕ) := Fin s × Fin s × Fin m
abbrev Edge (n m : ℕ) := Fin n × Fin n × Fin m
abbrev Location (s r m n : ℕ) := (((Lift s r ⊕ Fin m) ⊕ Closure s m) ⊕ Edge n m)

def variableIndex (s r m n : ℕ) : Location s r m n ≃ Fin (length s r m n) :=
  let one := ((tripleIndex s s r).sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv
  let two := (one.sumCongr (tripleIndex s s m)).trans finSumFinEquiv
  (two.sumCongr (tripleIndex n n m)).trans finSumFinEquiv

def liftIndex {s r m n : ℕ} (a p : Fin s) (j : Fin r) : Fin (length s r m n) :=
  variableIndex s r m n (.inl (.inl (.inl (a,p,j))))

def zeroIndex {s r m n : ℕ} (j : Fin m) : Fin (length s r m n) :=
  variableIndex s r m n (.inl (.inl (.inr j)))

def closureIndex {s r m n : ℕ} (a b : Fin s) (j : Fin m) : Fin (length s r m n) :=
  variableIndex s r m n (.inl (.inr (a,b,j)))

def edgeIndex {s r m n : ℕ} (u v : Fin n) (j : Fin m) : Fin (length s r m n) :=
  variableIndex s r m n (.inr (u,v,j))

@[simp] theorem lift_value {s r m n : ℕ} (a p : Fin s) (j : Fin r) :
    ((liftIndex (m := m) (n := n) a p j)).val = (a.val * s + p.val) * r + j.val := by
  change (tripleIndex s s r (a,p,j)).val = _
  exact triple_value a p j

@[simp] theorem zero_value {s r m n : ℕ} (j : Fin m) :
    ((zeroIndex (s := s) (r := r) (n := n) j)).val = s * s * r + j.val := rfl

@[simp] theorem closure_value {s r m n : ℕ} (a b : Fin s) (j : Fin m) :
    ((closureIndex (r := r) (n := n) a b j)).val =
      s * s * r + m + (a.val * s + b.val) * m + j.val := by
  change s * s * r + m + (tripleIndex s s m (a,b,j)).val = _
  simp only [triple_value, add_assoc]

@[simp] theorem edge_value {s r m n : ℕ} (u v : Fin n) (j : Fin m) :
    ((edgeIndex (s := s) (r := r) u v j)).val =
      s * s * r + m + s * s * m + (u.val * n + v.val) * m + j.val := by
  change s * s * r + m + s * s * m + (tripleIndex n n m (u,v,j)).val = _
  simp only [triple_value, add_assoc]

def assignments {s r m n : ℕ} (z : Bits (length s r m n))
    (key : Location s r m n) : Bit := z (variableIndex s r m n key)

theorem assignments_onto {s r m n : ℕ} :
    Function.Surjective (@assignments s r m n) := by
  intro desired
  refine ⟨desired ∘ (variableIndex s r m n).symm, ?_⟩
  funext key
  simp [assignments]

end RSGPaper.ChartLayout

end

section

set_option autoImplicit false

namespace RSGPaper.ChartLinearLifts

open RSGRecognition
open ChartTransporters
open ChartActions
open ChartLiftFamilies
open ChartTestSemantics
open ChartFactors

variable {V : Type} (G : SimpleGraph V) (ch : BinaryChart V)

def Known (base : Base ch) : Prop :=
  ∀ a p q, Between (adjacentAt G ch p q) (Target G ch a p q) (base a p q)

theorem locals_of_linear {m : ℕ} {K : Space m →ₗ[Bit] Profiles ch} {base : Base ch}
    (known : Known G ch base)
    (invariant : ∀ a (f : Profiles ch), f ∈ K.range → shiftProfile ch a f ∈ K.range)
    (preserves : ∀ f ∈ K.range, perm ch 0 f ∈ GraphAut G) (centers : EdgeCenters G ch K.range)
    (x : Variables ch m) (satisfies : LinearConditions G ch K base x) :
    ∃ laws : Closed ch K.range x.1, support ch K.range x.1 laws ≤ GraphAut G ∧ EdgeTests G ch K.range x.1 := by
  obtain ⟨graph, zero, mul, swaps⟩ := satisfies
  let laws : Closed ch K.range x.1 := ⟨invariant,
    ⟨x.2.1, zero.symm⟩, fun a b => ⟨x.2.2.1 (a,b), (mul a b).symm⟩⟩
  refine ⟨laws, support_automorphisms ch G laws preserves ?_, ?_⟩
  · intro a
    exact (graph_iff_linear G ch a (x.1 a) (base a) (known a)).mpr (graph a)
  · intro u v edge
    let a := ChartZeroLabels.direction ch u v
    let f := x.1 a + K (x.2.2.2 (u,v))
    refine ⟨f, ?_, (swaps u v edge).1, (swaps u v edge).2.1, (swaps u v edge).2.2, centers u v edge⟩
    refine ⟨x.2.2.2 (u,v), ?_⟩
    change _ = (x.1 a + K (x.2.2.2 (u,v))) + x.1 a
    rw [add_comm (x.1 a), add_cancel_right]

theorem linear_of_locals {m : ℕ} {K : Space m →ₗ[Bit] Profiles ch} {base : Base ch}
    (known : Known G ch base) {lift : Site ch → Profiles ch}
    (laws : Closed ch K.range lift) (automorphisms : support ch K.range lift laws ≤ GraphAut G)
    (edges : EdgeTests G ch K.range lift) :
    ∃ x : Variables ch m, x.1 = lift ∧ LinearConditions G ch K base x := by
  classical
  obtain ⟨z, zero⟩ := laws.zero
  have prodMem (a b : Site ch) := laws.mul a b
  choose mixed mul using prodMem
  have exists_edge (u v : V) : ∃ coefficient : Space m,
      G.Adj u v →
      let a := ChartZeroLabels.direction ch u v
      let f := lift a + K coefficient
      delta a f = 0 ∧
        f (ch.coord u).1 = (ch.coord u).2 + (ch.coord v).2 ∧
        f (ch.coord v).1 = (ch.coord v).2 + (ch.coord u).2 := by
    by_cases adjacent : G.Adj u v
    · obtain ⟨f, inside, square, first, second, _⟩ := edges u v adjacent
      obtain ⟨coefficient, value⟩ := inside
      refine ⟨coefficient, fun _ => ?_⟩
      have same : lift (ChartZeroLabels.direction ch u v) + K coefficient = f := by
        rw [value, add_comm (lift _), add_cancel_right]
      dsimp only
      rw [same]
      exact ⟨square,first,second⟩
    · exact ⟨0, fun h => (adjacent h).elim⟩
  choose witnesses exchanges using exists_edge
  refine ⟨(lift, z, fun p => mixed p.1 p.2, fun p => witnesses p.1 p.2), rfl, ?_⟩
  refine ⟨?_, zero.symm, fun a b => (mul a b).symm, exchanges⟩
  intro a
  exact (graph_iff_linear G ch a (lift a) (base a) (known a)).mp
    (automorphisms (lifts_mem ch laws a))

end RSGPaper.ChartLinearLifts

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.ChartPackedSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartLayout
open ChartModelSemantics

open OAI.MetricKMedian.Binary

@[simp] theorem vectorEquiv_value {s : ℕ} (p : Space s) :
    (vectorEquiv s p).val = vectorCode p := rfl

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "modelBits" => model data mask
local notation "sites" => (2 ^ ch.d)
local notation "rankWidth" => nkernel modelBits
local notation "N" => ChartLayout.length sites ch.r rankWidth n

theorem number_sites : nsites modelBits = sites := by
  change (positions data).length = _
  rw [positions_correct, List.length_range]

theorem number_vertices : nvertices modelBits = n := by
  change (vertices data).length = _
  rw [vertices_correct, List.length_range]

private theorem at_fin {A : ℕ} (i : Fin A) (x : Space A) : atIndex A i.val x = x i := by
  simp [atIndex, i.isLt]

theorem lift_index (x : Space N) (a p : Pos ch.d) (j : Fin ch.r) :
    liftLinear G isAdj ch mask a p x j =
      x (liftIndex (m := rankWidth) (n := n) (vectorEquiv ch.d a) (vectorEquiv ch.d p) j) := by
  have h := at_fin (liftIndex (m := rankWidth) (n := n) (vectorEquiv ch.d a) (vectorEquiv ch.d p) j) x
  simpa only [lift_value, liftLinear, LinearMap.pi_apply, vectorEquiv_value, liftStart,
    number_sites G isAdj ch mask, number_labels G isAdj ch mask] using h

theorem zero_index (x : Space N) (j : Fin rankWidth) :
    zeroLinear G isAdj ch mask x j = x (zeroIndex (s := sites) (r := ch.r) (n := n) j) := by
  have h := at_fin (zeroIndex (s := sites) (r := ch.r) (n := n) j) x
  simpa only [zero_value, zeroLinear, LinearMap.pi_apply, zeroOffset, liftSize,
    number_sites G isAdj ch mask, number_labels G isAdj ch mask] using h

theorem closure_index (x : Space N) (a b : Pos ch.d) (j : Fin rankWidth) :
    closureLinear G isAdj ch mask a b x j =
      x (closureIndex (r := ch.r) (n := n) (vectorEquiv ch.d a) (vectorEquiv ch.d b) j) := by
  have h := at_fin (closureIndex (r := ch.r) (n := n) (vectorEquiv ch.d a) (vectorEquiv ch.d b) j) x
  simpa only [closure_value, closureLinear, LinearMap.pi_apply, vectorEquiv_value, closureStart, closureOffset,
    zeroOffset, liftSize, number_sites G isAdj ch mask, number_labels G isAdj ch mask] using h

theorem edge_index (x : Space N) (u v : Fin n) (j : Fin rankWidth) :
    edgeLinear G isAdj ch mask u v x j = x (edgeIndex (s := sites) (r := ch.r) u v j) := by
  have h := at_fin (edgeIndex (s := sites) (r := ch.r) u v j) x
  simpa only [edge_value, edgeLinear, LinearMap.pi_apply, edgeStart, edgeOffset, closureOffset,
    zeroOffset, liftSize, number_sites G isAdj ch mask, number_labels G isAdj ch mask, number_vertices G isAdj ch mask] using h

theorem extract_onto : Function.Surjective (extract G isAdj ch mask) := by
  intro value
  let index := vectorEquiv ch.d
  let wanted : Location sites ch.r rankWidth n → Bit
    | .inl (.inl (.inl (a,p,j))) => value.1 (index.symm a) (index.symm p) j
    | .inl (.inl (.inr j)) => value.2.1 j
    | .inl (.inr (a,b,j)) => value.2.2.1 (index.symm a,index.symm b) j
    | .inr (u,v,j) => value.2.2.2 (u,v) j
  obtain ⟨x, reads⟩ := assignments_onto wanted
  refine ⟨x, Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · funext a p j
    change liftLinear G isAdj ch mask a p x j = _
    rw [lift_index]
    have h := congrFun reads (.inl (.inl (.inl (index a,index p,j))))
    simpa [assignments, wanted, liftIndex, index] using h
  · funext j
    change zeroLinear G isAdj ch mask x j = _
    rw [zero_index]
    have h := congrFun reads (.inl (.inl (.inr j)))
    simpa [assignments, wanted, zeroIndex] using h
  · funext ab j
    rcases ab with ⟨a,b⟩
    change closureLinear G isAdj ch mask a b x j = _
    rw [closure_index]
    have h := congrFun reads (.inl (.inr (index a,index b,j)))
    simpa [assignments, wanted, closureIndex, index] using h
  · funext uv j
    rcases uv with ⟨u,v⟩
    change edgeLinear G isAdj ch mask u v x j = _
    rw [edge_index]
    have h := congrFun reads (.inr (u,v,j))
    simpa [assignments, wanted, edgeIndex] using h

end Valid

end RSGPaper.ChartPackedSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 650000

noncomputable section

namespace RSGPaper.ChartLiftSolverSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartPackedSemantics
open ChartPackedEquations
open ChartEquationIndex

open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "N" => ChartLayout.length (2 ^ ch.d) ch.r rankWidth n
local notation "K" => kernel G isAdj ch mask
local notation "X" => Space N

theorem local_of_all (h : allKnown q = true) (a p t : Pos ch.d) :
    NumericTransporters.known (slot G isAdj ch a p t) = true := by
  have member : (vectorCode a,vectorCode p,vectorCode t) ∈ shifts q := by
    change (vectorCode a, (vectorCode p, vectorCode t)) ∈
      (positions data).product ((positions data).product (positions data))
    exact List.mem_product.mpr ⟨site_mem G isAdj ch a,
      List.mem_product.mpr ⟨site_mem G isAdj ch p,site_mem G isAdj ch t⟩⟩
  have check : (shifts q).all (localKnown q) = true := h
  exact (List.all_eq_true.mp check) (vectorCode a,vectorCode p,vectorCode t) member

theorem all_known_of_lifts (f : Pos ch.d → Profiles ch)
    (allowed : ∀ a, perm ch a (f a) ∈ GraphAut G) : allKnown q = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,p,t⟩ member
  obtain ⟨aMem,rest⟩ := product_mem_iff.mp member
  obtain ⟨pMem,tMem⟩ := product_mem_iff.mp rest
  obtain ⟨a,rfl⟩ := site_decode G isAdj ch a aMem
  obtain ⟨p,rfl⟩ := site_decode G isAdj ch p pMem
  obtain ⟨t,rfl⟩ := site_decode G isAdj ch t tMem
  exact (NumericTransporters.known_correct G isAdj ch a p t).mpr
    ⟨f a p,f a t,(graph_iff G ch a (f a)).mp (allowed a) p t⟩

@[simp] theorem labelOf_code (f : Lab ch.r) : labelOf ch (vectorCode f) = f := by
  unfold labelOf
  calc
    _ = (vectorEquiv ch.r).symm (vectorEquiv ch.r f) := by
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt (vectorCode_lt f))
    _ = f := (vectorEquiv ch.r).symm_apply_apply f

theorem base_spec (h : allKnown q = true) (a p t : Pos ch.d) :
    let val := chosenBase G isAdj ch a p t
    NumericTransporters.baseOffset (slot G isAdj ch a p t) = (vectorCode val.1,vectorCode val.2) ∧
      Between (adjacentAt G ch p t) (Target G ch a p t) val := by
  have knownAt := local_of_all G isAdj ch mask h a p t
  obtain ⟨u,v,raw,law⟩ := NumericTransporters.first_correct G isAdj ch a p t knownAt
  have same : chosenBase G isAdj ch a p t = (u,v) := by
    simp only [chosenBase]
    change (labelOf ch (NumericTransporters.baseOffset (slot G isAdj ch a p t)).1,
      labelOf ch (NumericTransporters.baseOffset (slot G isAdj ch a p t)).2) = _
    change NumericTransporters.baseOffset (slot G isAdj ch a p t) = _ at raw
    rw [raw]
    simp
  dsimp only
  rw [same]
  exact ⟨raw, law⟩

theorem chosen_known (h : allKnown q = true) : Known G ch (chosenBase G isAdj ch) :=
  fun a p t => (base_spec G isAdj ch mask h a p t).2

end Valid

end RSGPaper.ChartLiftSolverSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable section

namespace RSGPaper.ChartLiftSolverSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartPackedSemantics
open ChartPackedEquations
open ChartEquationIndex
open ChartTestSemantics

open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "N" => ChartLayout.length (2 ^ ch.d) ch.r rankWidth n
local notation "K" => kernel G isAdj ch mask
local notation "decoded" => LinearMap.range (kernel G isAdj ch mask)
local notation "X" => Space N



end Valid

end RSGPaper.ChartLiftSolverSemantics

end

open RSGRecognition RSGPaper.ChartLiftFamilies RSGPaper.ChartActions RSGPaper.ChartTransporters
open RSGPaper.ChartLinearLifts RSGPaper.ChartTestSemantics RSGPaper.ChartPackedSemantics
open RSGPaper.ChartPackedEquations RSGPaper.ChartModelBits RSGPaper.ChartNumericInput
open RSGPaper.ChartLiftSolverSemantics

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (mask : ℕ)
    (invariant : ∀ (a : RSGPaper.Pos ch.d) (f : Profiles ch),
      f ∈ (kernel G isAdj ch mask).range → shiftProfile ch a f ∈ (kernel G isAdj ch mask).range)
    (preserves : ∀ f ∈ (kernel G isAdj ch mask).range, perm ch 0 f ∈ GraphAut G)
    (centers : EdgeCenters G ch (kernel G isAdj ch mask).range) :
    liftsExist (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask) = true ↔
      ∃ (lift : RSGPaper.Pos ch.d → Profiles ch) (laws : Closed ch (kernel G isAdj ch mask).range lift),
        support ch (kernel G isAdj ch mask).range lift laws ≤ GraphAut G ∧
          EdgeTests G ch (kernel G isAdj ch mask).range lift := by
  rw [liftsExist, Bool.and_eq_true]
  constructor
  · rintro ⟨known, assignment⟩
    obtain ⟨x, rows⟩ := (solve_rows G isAdj ch mask known).mp assignment
    have typed := (rows_are_conditions G isAdj ch mask x).mp rows
    exact ⟨(extract G isAdj ch mask x).1, locals_of_linear G ch (chosen_known G isAdj ch mask known)
      invariant preserves centers (extract G isAdj ch mask x) typed⟩
  · rintro ⟨lift,laws,allowed,edges⟩
    have has := all_known_of_lifts G isAdj ch mask lift (fun a => allowed (lifts_mem ch laws a))
    obtain ⟨typed,_,solves⟩ :=
      linear_of_locals G ch (chosen_known G isAdj ch mask has) laws allowed edges
    obtain ⟨x, agreement⟩ := extract_onto G isAdj ch mask typed
    rw [← agreement] at solves
    exact ⟨has, (solve_rows G isAdj ch mask has).mpr ⟨x, (rows_are_conditions G isAdj ch mask x).mpr solves⟩⟩
