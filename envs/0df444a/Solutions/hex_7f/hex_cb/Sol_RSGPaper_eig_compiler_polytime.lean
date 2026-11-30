-- Prove2me | solution 1 for RSGPaper.eig_compiler_polytime
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T02:47:37.938147+00:00
-- url     : https://prove2.me/submissions/7ffbac00-cf9e-416b-814b-9ea0aadbc104

import Definitions.hex_00.hex_45.Def_rsg_paper_eig_compiler

-- From Work_EIGFormulaData
section

set_option autoImplicit false

namespace RSGPaper.EIGFormulaData

open RSGRecognition

def width (n : ℕ) : ℕ := n.log2 + 1

theorem width_bound (n : ℕ) : 2 ^ width n ≤ 2 * (n + 1) := by
  by_cases zero : n = 0
  · subst n
    decide
  · have smaller := Nat.log2_self_le zero
    rw [width, pow_succ]
    omega

end RSGPaper.EIGFormulaData

end

-- From Work_VIGSATParser
section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.VIGSATParser

open RSGRecognition OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

private theorem readLiteral_rest_length (w : RSGRecognition.Word) : (readLiteral w).2.length ≤ w.length :=
  (QMCNumericRuntime.readNat_rest_length w.tail).trans (by simp)

private theorem readClause_rest_length (w : RSGRecognition.Word) : (readClause w).2.length ≤ w.length :=
  (readLiteral_rest_length _).trans ((readLiteral_rest_length _).trans (readLiteral_rest_length _))

/-! The computation certificate for the parser and validity check. -/

section Runtime

open QMCNumericRuntime

@[fun_prop] theorem list_all_poly {A B : Type} [Coding A] [Coding B] [Inhabited B]
    {p : A → B → Bool} {as : A → List B}
    (test : Poly (fun x : A × B => p x.1 x.2)) (items : Poly as) :
    Poly (fun x => (as x).all (p x)) :=
  ⟨((PolyProgram.identity enc).fanout items.program).comp (test.program.listAllWith default)⟩

@[fun_prop] theorem boolEq_poly : Poly (fun x : Bool × Bool => x.1 == x.2) :=
  ⟨PolyProgram.boolEq.congr _ (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)⟩

@[fun_prop] theorem bits_poly : Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

@[fun_prop] private theorem readLiteral_poly : Poly readLiteral := by
  unfold readLiteral
  fun_prop

@[fun_prop] private theorem readClause_poly : Poly readClause := by
  unfold readClause
  fun_prop

@[fun_prop] private theorem step_poly : Poly (fun p : ParseState × Bool => step p.1 p.2) := by
  unfold step
  fun_prop

private noncomputable def clauseBound : Polynomial ℕ := readClause_poly.program.sizeBound.comp (3 * X)

private theorem clause_width (w : RSGRecognition.Word) : (enc (readClause w).1).length ≤ clauseBound.eval w.length := by
  have bound := readClause_poly.program.length_bound w
  change (encodePair enc (encodeList encodeBool) (readClause w)).length ≤
    readClause_poly.program.sizeBound.eval (encodeList encodeBool w).length at bound
  simp only [encodePair_length, booleanList_encoding_length] at bound
  simp only [clauseBound, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

private theorem fold_bounds (fuel : RSGRecognition.Word) (w : RSGRecognition.Word) (cs : Clauses) :
    (fuel.foldl step (w, cs)).1.length ≤ w.length ∧
    (enc (fuel.foldl step (w, cs)).2).length ≤ (enc cs).length +
      fuel.length * (2 * clauseBound.eval w.length + 1) := by
  induction fuel generalizing w cs with
  | nil => simp
  | cons b fuel ih =>
    simp only [List.foldl_cons, step, List.length_cons]
    split
    · have h := ih w cs
      have larger : fuel.length * (2 * clauseBound.eval w.length + 1) ≤
          (fuel.length + 1) * (2 * clauseBound.eval w.length + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact ⟨h.1, h.2.trans (by omega)⟩
    · have hr := readClause_rest_length w
      have h := ih (readClause w).2 ((readClause w).1 :: cs)
      have monotone := polynomial_eval_mono clauseBound hr
      have appendWidth := clause_width w
      have compare : fuel.length * (2 * clauseBound.eval (readClause w).2.length + 1) ≤
          fuel.length * (2 * clauseBound.eval w.length + 1) := Nat.mul_le_mul_left _ (by omega)
      refine ⟨h.1.trans hr, h.2.trans ?_⟩
      change (encodeList enc ((readClause w).1 :: cs)).length + _ ≤ (encodeList enc cs).length + _
      simp only [EncodedList.cons_length, Nat.add_mul, one_mul]
      omega

private noncomputable def foldBound : Polynomial ℕ :=
  X + X * (2 * clauseBound + 1)

private theorem fold_size (as : RSGRecognition.Word) (b : ParseState) (pre suf : RSGRecognition.Word)
    (parts : as = pre ++ suf) :
    (enc (pre.foldl step b)).length ≤ foldBound.eval (encodePair (encodeList encodeBool) enc (as, b)).length := by
  let N := (encodePair (encodeList encodeBool) enc (as, b)).length
  have pair_length (s : ParseState) : (enc s).length = 6 * s.1.length + 1 + (enc s.2).length := by
    change (encodePair (encodeList encodeBool) enc s).length = _
    simp only [encodePair_length, booleanList_encoding_length]
    omega
  have init : (enc b).length ≤ N := by
    simp only [N, encodePair_length]
    omega
  have width : b.1.length ≤ N := by rw [pair_length] at init; omega
  have fuel : pre.length ≤ N := by
    simp [N, encodePair_length, booleanList_encoding_length, parts]
    omega
  have h := fold_bounds pre b.1 b.2
  change (pre.foldl step b).1.length ≤ b.1.length ∧
    (enc (pre.foldl step b).2).length ≤ (enc b.2).length +
      pre.length * (2 * clauseBound.eval b.1.length + 1) at h
  have growth : (enc (pre.foldl step b)).length ≤ (enc b).length +
      pre.length * (2 * clauseBound.eval b.1.length + 1) := by
    rw [pair_length, pair_length]
    omega
  have compare := polynomial_eval_mono clauseBound width
  have product : pre.length * (2 * clauseBound.eval b.1.length + 1) ≤
      N * (2 * clauseBound.eval N + 1) := Nat.mul_le_mul fuel (by omega)
  change _ ≤ foldBound.eval N
  simp only [foldBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

@[fun_prop] private theorem fold_poly : Poly (fun x : RSGRecognition.Word × ParseState => x.1.foldl step x.2) :=
  ⟨step_poly.program.listFold false foldBound fold_size⟩

@[fun_prop] theorem parse_poly : Poly parse := by
  unfold parse
  have asInput : Poly (id : RSGRecognition.Word → RSGRecognition.Word) := Poly.identity
  have initial : Poly (fun _ : RSGRecognition.Word => ([] : Clauses)) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const (α := RSGRecognition.Word) (β := Clauses) []
  have run := fold_poly.comp (asInput.pair (asInput.pair initial))
  exact parser_reverse_poly.comp (Poly.snd.comp run)

@[fun_prop] private theorem renderLiteral_poly : Poly renderLiteral := by
  unfold renderLiteral
  fun_prop

@[fun_prop] private theorem renderClause_poly : Poly renderClause := by
  unfold renderClause
  fun_prop

@[fun_prop] private theorem renderFormula_poly : Poly renderFormula := by
  unfold renderFormula
  apply Poly.list_flatMap
  · exact renderClause_poly.comp Poly.snd
  · exact Poly.identity

private theorem wordEq (v : RSGRecognition.Word × RSGRecognition.Word) :
    (v.1 == v.2) = (decide (v.1.length = v.2.length) && (List.range v.1.length).all
      (fun i => v.1[i]?.getD false == v.2[i]?.getD false)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h, hh⟩
    apply List.ext_getElem h
    intro i h1 h2
    simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using hh i h1

@[fun_prop] private theorem wordEq_poly : Poly (fun v : RSGRecognition.Word × RSGRecognition.Word => v.1 == v.2) := by
  let left : (RSGRecognition.Word × RSGRecognition.Word) × ℕ → Bool :=
    fun x => x.1.1[x.2]?.getD false
  let right : (RSGRecognition.Word × RSGRecognition.Word) × ℕ → Bool :=
    fun x => x.1.2[x.2]?.getD false
  have leftTime : Poly left := Poly.list_getD_comp false (Poly.fst.comp Poly.fst) Poly.snd
  have rightTime : Poly right := Poly.list_getD_comp false (Poly.snd.comp Poly.fst) Poly.snd
  have tests := boolEq_poly.comp (leftTime.pair rightTime)
  have indices := Poly.list_indices.comp (Poly.fst : Poly (Prod.fst : RSGRecognition.Word × RSGRecognition.Word → _))
  have equalLength : Poly (fun v : RSGRecognition.Word × RSGRecognition.Word => decide (v.1.length = v.2.length)) :=
    Poly.nat_eq_comp (Poly.list_length.comp Poly.fst) (Poly.list_length.comp Poly.snd)
  have test : Poly (fun v : RSGRecognition.Word × RSGRecognition.Word =>
    decide (v.1.length = v.2.length) && (List.range v.1.length).all
      (fun i => v.1[i]?.getD false == v.2[i]?.getD false)) :=
    Poly.bool_and.comp (equalLength.pair (list_all_poly tests indices))
  exact ⟨test.program.congr _ (fun v => (wordEq v).symm)⟩

@[fun_prop] theorem canonical_poly : Poly canonical := by
  unfold canonical
  exact wordEq_poly.comp (Poly.pair (renderFormula_poly.comp parse_poly) Poly.identity)

end Runtime
end RSGPaper.VIGSATParser

end

-- From Work_VIGNumericTails
section

namespace RSGPaper.VIGNumericVertices
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem productList_poly {A B C : Type} [Coding A] [Coding B] [Coding C] [Inhabited A]
    [Inhabited B] {as : C → List A} {bs : C → List B} (ha : Poly as) (hb : Poly bs) :
    Poly (fun x => List.product (as x) (bs x)) := by
  unfold List.product
  apply Poly.list_flatMap _ ha
  exact Poly.list_map (by fun_prop) (hb.comp Poly.fst)

end RSGPaper.VIGNumericVertices

end

-- From Work_EIGNumericRuntime
section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime RSGPaper.VIGNumericVertices
open RSGPaper.VIGSATParser (bits_poly)

@[fun_prop] theorem div_poly : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩

@[fun_prop] theorem mod_poly : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

@[fun_prop] theorem div_comp {A : Type} [Coding A] {a b : A → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := div_poly.comp (ha.pair hb)

@[fun_prop] theorem mod_comp {A : Type} [Coding A] {a b : A → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x % b x) := mod_poly.comp (ha.pair hb)

@[fun_prop] theorem bits_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩

@[fun_prop] theorem widthFuel_poly : Poly widthFuel := by unfold widthFuel; fun_prop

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

theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp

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

-- From Work_EIGRawData
section

set_option autoImplicit false

namespace RSGPaper.EIGRawData

open OAI.MetricKMedian.Binary.Automatic
open RSGRecognition EIGNumericRuntime
open VIGSATParser (Clauses Triple toFormula toClause)

@[fun_prop] theorem literalIds_poly : Poly literalIds := by unfold literalIds; fun_prop

@[fun_prop] theorem occurrences_poly : Poly occurrences :=
  Poly.list_flatMap (f := fun _ t => literalIds t) (literalIds_poly.comp Poly.snd) Poly.identity

@[fun_prop] theorem varFuel_poly : Poly varFuel := by unfold varFuel; fun_prop
@[fun_prop] theorem rowFuel_poly : Poly rowFuel := by unfold rowFuel; fun_prop
@[fun_prop] theorem positionFuel_poly : Poly positionFuel := by unfold positionFuel; fun_prop

@[fun_prop] theorem variableOrdinal_poly : Poly (fun x : List ℕ × ℕ => variableOrdinal x.1 x.2) := by
  unfold variableOrdinal List.idxOf
  have tested : Poly (fun p : (List ℕ × ℕ) × ℕ => p.2 == p.1.2) := by
    have decidableEq : Poly (fun p : (List ℕ × ℕ) × ℕ => decide (p.2 = p.1.2)) := by fun_prop
    have law : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
    exact ⟨decidableEq.program.congr _ (fun _ => law _ _ (by rw [decide_eq_true_eq, beq_iff_eq]))⟩
  exact Poly.list_findIdx (f := fun x v => v == x.2) tested Poly.fst

@[fun_prop] theorem matchesLiteral_poly :
    Poly (fun x : List ℕ × ℕ × Bool × Literal => matchesLiteral x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold matchesLiteral
  fun_prop

@[fun_prop] theorem dataBit_poly :
    Poly (fun x : Clauses × ℕ × ℕ × Bool => dataBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold dataBit
  fun_prop

theorem occurrences_size (cs : Clauses) : (occurrences cs).length = 3 * cs.length := by
  induction cs with
  | nil => rfl
  | cons head tail ih =>
    change (literalIds head ++ occurrences tail).length = 3 * (tail.length + 1)
    simp [literalIds, ih]
    omega

end RSGPaper.EIGRawData

end

-- From Work_EIGLinearSolve
section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSolve

/-- Column elimination preserves satisfiability and needs only one pass per variable. -/
theorem addRows_length (a b : Word) : (addRows a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addRows]
    | cons y b => simp [addRows, ih, Nat.succ_max_succ]

theorem eliminate_length (rows : List Row) : (eliminate rows).length = rows.length := by
  unfold eliminate
  cases rows.find? first <;> simp

end RSGPaper.EIGLinearSolve

end

-- From Work_EIGRawShape
section

set_option autoImplicit false

namespace RSGPaper.EIGRawShape

open OAI.MetricKMedian.Binary.Automatic EIGNumericRuntime EIGRawData
open VIGSATParser (Clauses toFormula)

@[fun_prop] theorem copies_poly (n : ℕ) : Poly (copies n) := by
  induction n with
  | zero => exact OAI.MetricKMedian.Binary.Automatic.Poly.const []
  | succ n ih => exact Poly.list_append.comp (Poly.identity.pair ih)

theorem copies_length (n : ℕ) (input : List Bool) : (copies n input).length = n * input.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

@[fun_prop] theorem literalFuel_poly : Poly literalFuel := by unfold literalFuel; fun_prop

@[fun_prop] theorem fieldFuel_poly : Poly fieldFuel := by unfold fieldFuel; fun_prop

@[fun_prop] theorem siteFuel_poly : Poly siteFuel := by unfold siteFuel; fun_prop

@[fun_prop] theorem siteCount_poly : Poly siteCount := powerOfTwo_poly.comp siteFuel_poly
@[fun_prop] theorem positionCount_poly : Poly positionCount := by unfold positionCount; fun_prop
@[fun_prop] theorem fieldCount_poly : Poly fieldCount := Poly.list_length.comp fieldFuel_poly
@[fun_prop] theorem labelCount_poly : Poly labelCount := powerOfTwo_poly.comp fieldFuel_poly
@[fun_prop] theorem kernelSize_poly : Poly kernelSize := by unfold kernelSize; fun_prop
@[fun_prop] theorem wordWidth_poly : Poly wordWidth := by unfold wordWidth EIGGridCircuit.Width; fun_prop
@[fun_prop] theorem tapWidth_poly : Poly tapWidth := by unfold tapWidth; fun_prop
@[fun_prop] theorem lowIndex_poly : Poly lowIndex := by unfold lowIndex; fun_prop

theorem siteCount_correct (cs : Clauses) :
    siteCount cs = 2 ^ ((positionFuel cs).length + (positionFuel cs).length + 1) := by
  simp [siteCount, siteFuel, powerOfTwo_value, Nat.add_assoc]

theorem positionCount_correct (cs : Clauses) : positionCount cs = 2 ^ ((positionFuel cs).length + (positionFuel cs).length) := by
  simp [positionCount, powerOfTwo_value]

@[fun_prop] theorem polynomialBudget_poly : Poly polynomialBudget := by unfold polynomialBudget; fun_prop

theorem polynomialBudget_length (cs : Clauses) : (polynomialBudget cs).length = 2 ^ 220 * (cs.length + 1) ^ 64 := by
  simp [polynomialBudget, scaleTwo_length, budgetPower_length]

end RSGPaper.EIGRawShape

end

-- From Work_EIGRawBounds
section

set_option autoImplicit false

namespace RSGPaper.EIGRawBounds

open OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime EIGRawShape EIGRawData
open VIGSATParser (Clauses toFormula)

theorem binary_position_bound (cs : Clauses) : 2 ^ (positionFuel cs).length ≤ 32 * (cs.length + 1) ^ 2 := by
  rw [show (positionFuel cs).length = (varFuel cs).length + 1 + (rowFuel cs).length by
    simp only [positionFuel, List.length_append, List.length_cons]
    omega]
  rw [varFuel, rowFuel, widthFuel_length, widthFuel_length, occurrences_size, pow_add, pow_add]
  have first := EIGFormulaData.width_bound (3 * cs.length)
  have last := EIGFormulaData.width_bound cs.length
  calc
    _ ≤ 2 * (3 * cs.length + 1) * 2 * (2 * (cs.length + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 2 first) last
    _ = (8 * (3 * cs.length + 1)) * (cs.length + 1) := by ring
    _ ≤ _ := by
      rw [pow_two, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)

theorem degree_budget (n e c : ℕ) (ceiling : c ≤ 2 ^ 220) (degree : e ≤ 64) :
    c * (n + 1) ^ e ≤ 2 ^ 220 * (n + 1) ^ 64 :=
  Nat.mul_le_mul ceiling (Nat.pow_le_pow_right (Nat.succ_pos n) degree)

theorem sites_bound (cs : Clauses) : siteCount cs ≤ (polynomialBudget cs).length := by
  rw [siteCount_correct, pow_add, pow_add, ← pow_two, polynomialBudget_length]
  have power := Nat.pow_le_pow_left (binary_position_bound cs) 2
  calc
    (2 ^ (positionFuel cs).length) ^ 2 * 2 ≤ (32 * (cs.length + 1) ^ 2) ^ 2 * 2 := Nat.mul_le_mul_right 2 power
    _ = 2048 * (cs.length + 1) ^ 4 := by ring
    _ ≤ _ := degree_budget cs.length 4 2048 (by decide) (by decide)

theorem positions_bound (cs : Clauses) : positionCount cs ≤ (polynomialBudget cs).length := by
  have size := sites_bound cs
  rw [siteCount_correct] at size
  rw [positionCount_correct]
  omega

theorem fields_bound (cs : Clauses) : fieldCount cs ≤ 50 + 29 * (positionFuel cs).length := by
  have literal : (literalFuel cs).length ≤ (positionFuel cs).length := by
    simp [literalFuel, positionFuel]
  simp only [fieldCount, fieldFuel, List.length_append, List.length_replicate, copies_length]
  omega

theorem labels_bound (cs : Clauses) : labelCount cs ≤ (polynomialBudget cs).length := by
  rw [labelCount, powerOfTwo_value, polynomialBudget_length]
  have exp := fields_bound cs
  have bound : (fieldFuel cs).length ≤ 50 + (positionFuel cs).length * 29 := by
    simpa [fieldCount, Nat.mul_comm] using exp
  calc
    _ ≤ 2 ^ (50 + (positionFuel cs).length * 29) := Nat.pow_le_pow_right (by decide) bound
    _ = 2 ^ 50 * (2 ^ (positionFuel cs).length) ^ 29 := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ 50 * (32 * (cs.length + 1) ^ 2) ^ 29 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (binary_position_bound cs) _)
    _ = (2 ^ 195) * (cs.length + 1) ^ 58 := by
      rw [mul_pow, ← pow_mul, ← mul_assoc]
      norm_num
    _ ≤ _ := degree_budget cs.length 58 (2 ^ 195) (by decide) (by decide)

theorem kernel_bound (cs : Clauses) : kernelSize cs ≤ (polynomialBudget cs).length := by
  have k : (positionFuel cs).length ≤ 2 ^ (positionFuel cs).length := Nat.lt_two_pow_self.le
  have f : fieldCount cs ≤ 978 * (cs.length + 1) ^ 2 := by
    have bound := (fields_bound cs).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 29 (k.trans (binary_position_bound cs))) 50)
    have nz : 1 ≤ (cs.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  have s : siteCount cs ≤ 2048 * (cs.length + 1) ^ 4 := by
    rw [siteCount_correct, pow_add, pow_add, ← pow_two]
    calc
      _ ≤ (32 * (cs.length + 1) ^ 2) ^ 2 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (binary_position_bound cs) 2)
      _ = _ := by ring
  rw [kernelSize, polynomialBudget_length]
  calc
    _ ≤ (2048 * (cs.length + 1) ^ 4) * (978 * (cs.length + 1) ^ 2) := Nat.mul_le_mul s f
    _ = (2048 * 978) * (cs.length + 1) ^ 6 := by ring
    _ ≤ _ := degree_budget cs.length 6 (2048 * 978) (by decide) (by decide)

@[fun_prop] theorem siteCodes_poly : Poly (fun cs => List.range (siteCount cs)) :=
  range_poly polynomialBudget_poly siteCount_poly sites_bound

@[fun_prop] theorem positionCodes_poly : Poly (fun cs => List.range (positionCount cs)) :=
  range_poly polynomialBudget_poly positionCount_poly positions_bound

@[fun_prop] theorem labelCodes_poly : Poly (fun cs => List.range (labelCount cs)) :=
  range_poly polynomialBudget_poly labelCount_poly labels_bound

@[fun_prop] theorem kernelCodes_poly : Poly (fun cs => List.range (kernelSize cs)) :=
  range_poly polynomialBudget_poly kernelSize_poly kernel_bound

end RSGPaper.EIGRawBounds

end

-- From Work_EIGRawGates
section

set_option autoImplicit false

namespace RSGPaper.EIGRawGates

open OAI.MetricKMedian.Binary.Automatic EIGGridCircuit EIGRawShape EIGRawData
open VIGSATParser (Clauses toFormula)

@[fun_prop] theorem checksAtPosition_poly : Poly (fun x : ℕ × ℕ × ℕ => checksAtPosition x.1 x.2.1 x.2.2) := by
  unfold checksAtPosition positionSlot positionChain andGate xorGate
  dsimp only
  fun_prop

@[fun_prop] theorem checksAtLiteral_poly : Poly (fun x : ℕ × ℕ × ℕ => checksAtLiteral x.1 x.2.1 x.2.2) := by
  unfold checksAtLiteral positionSlot literalSlot literalChain andGate xorGate
  dsimp only
  fun_prop

@[fun_prop] theorem checksAtAll_poly : Poly (fun x : ℕ × ℕ => checksAtAll x.1 x.2) := by
  unfold checksAtAll positionSlot positionChain literalChain andGate xorGate zeroGate
  fun_prop

@[fun_prop] theorem checks_poly : Poly checks := by
  unfold checks
  let dims (cs : Clauses) := ((positionFuel cs).length, (literalFuel cs).length)
  have dimensions : Poly dims := by unfold dims; fun_prop
  have dimensionAndIndex : Poly (fun x : Clauses × ℕ => ((dims x.1).1, (dims x.1).2, x.2)) := by
    exact ((Poly.fst.comp dimensions |>.comp Poly.fst).pair ((Poly.snd.comp dimensions |>.comp Poly.fst).pair Poly.snd))
  have positions : Poly (fun cs : Clauses => (List.range (dims cs).1).flatMap (checksAtPosition (dims cs).1 (dims cs).2)) :=
    Poly.list_flatMap (f := fun cs i => checksAtPosition (dims cs).1 (dims cs).2 i)
      (checksAtPosition_poly.comp dimensionAndIndex) (Poly.list_indices.comp positionFuel_poly)
  have literals : Poly (fun cs : Clauses => (List.range (dims cs).2).flatMap (checksAtLiteral (dims cs).1 (dims cs).2)) :=
    Poly.list_flatMap (f := fun cs i => checksAtLiteral (dims cs).1 (dims cs).2 i)
      (checksAtLiteral_poly.comp dimensionAndIndex) (Poly.list_indices.comp literalFuel_poly)
  exact Poly.list_append.comp ((checksAtAll_poly.comp dimensions).pair (Poly.list_append.comp (positions.pair literals)))

end RSGPaper.EIGRawGates

end

-- From Work_EIGLinearRuntime
section

set_option autoImplicit false

namespace RSGPaper.EIGLinearRuntime

open EIGLinearSolve
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open RSGPaper.VIGSATParser (list_all_poly)
open QMCNumericRuntime
open Polynomial

@[fun_prop] theorem xor_poly : Poly (fun x : Bool × Bool => (x.1 ^^ x.2)) := by
  have program : Poly (fun x : Bool × Bool => (x.1 || x.2) && !(x.1 && x.2)) := by fun_prop
  exact ⟨program.program.congr _ (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)⟩

@[fun_prop] theorem xor_comp {C : Type} [Coding C] {a b : C → Bool} (ha : Poly a) (hb : Poly b) :
    Poly (fun c => a c ^^ b c) := xor_poly.comp (ha.pair hb)

def addFast (x : Word × Word) : Word :=
  (x.1.zip x.2).map (fun p => p.1 ^^ p.2) ++ (x.1.drop x.2.length ++ x.2.drop x.1.length)

theorem addFast_correct (a b : Word) : addFast (a, b) = addRows a b := by
  induction a generalizing b with
  | nil => simp [addFast, addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addFast, addRows]
    | cons y b =>
      have h := ih b
      simp [addFast, addRows, ← h]

@[fun_prop] theorem addRows_poly : Poly (fun x : Word × Word => addRows x.1 x.2) := by
  have zipped : Poly (fun x : Word × Word => x.1.zip x.2) := Poly.list_zip
  have both : Poly (fun x : Word × Word => (x.1.zip x.2).map (fun p => p.1 ^^ p.2)) :=
    Poly.list_map (f := fun _ (p : Bool × Bool) => p.1 ^^ p.2) (xor_poly.comp Poly.snd) zipped
  have left : Poly (fun x : Word × Word => x.1.drop x.2.length) :=
    parser_drop_poly.comp (Poly.fst.pair (Poly.list_length.comp Poly.snd))
  have right : Poly (fun x : Word × Word => x.2.drop x.1.length) :=
    parser_drop_poly.comp (Poly.snd.pair (Poly.list_length.comp Poly.fst))
  have fast : Poly addFast := Poly.list_append.comp (both.pair (Poly.list_append.comp (left.pair right)))
  exact ⟨fast.program.congr _ (fun ⟨a, b⟩ => addFast_correct a b)⟩

@[fun_prop] theorem first_poly : Poly first := by unfold first; fun_prop

@[fun_prop] theorem dropFirst_poly : Poly dropFirst := by unfold dropFirst; fun_prop

@[fun_prop] theorem eliminateWith_poly : Poly (fun x : Row × Row => eliminateWith x.1 x.2) := by
  unfold eliminateWith
  fun_prop

def selection (rows : List Row) : Row := rows[rows.findIdx first]?.getD ([], false)

theorem selection_eq (rows : List Row) : selection rows = (rows.find? first).getD ([], false) := by
  rw [selection, List.find?_eq_getElem?_findIdx]

def eliminateFast (rows : List Row) : List Row := rows.map (eliminateWith (selection rows))

theorem eliminateFast_correct (rows : List Row) : eliminateFast rows = eliminate rows := by
  unfold eliminateFast eliminate
  rw [selection_eq]
  cases h : rows.find? first with
  | some found => rfl
  | none =>
    apply List.map_congr_left
    intro r seen
    have notFirst := (List.find?_eq_none.mp h) r seen
    simp [eliminateWith, notFirst]

@[fun_prop] theorem selection_poly : Poly selection := by
  unfold selection
  have find : Poly (fun rows : List Row => rows.findIdx first) := Poly.list_findIdx
    (f := fun (_ : List Row) r => first r) (first_poly.comp Poly.snd) Poly.identity
  exact Poly.list_getD_comp ([], false) Poly.identity find

@[fun_prop] theorem eliminate_poly : Poly eliminate := by
  have fast : Poly eliminateFast := by unfold eliminateFast; fun_prop
  exact ⟨fast.program.congr _ eliminateFast_correct⟩

private theorem tail_le (s : Word) : s.tail.length ≤ s.length := by cases s <;> simp

theorem eliminate_width (rows : List Row) (m : ℕ) (bounded : ∀ r ∈ rows, r.1.length ≤ m) :
    ∀ r ∈ eliminate rows, r.1.length ≤ m := by
  unfold eliminate
  cases h : rows.find? first with
  | none =>
    intro r member
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
    exact (tail_le x.1).trans (bounded x inside)
  | some pivot =>
    intro r member
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
    have pivotWidth := bounded pivot (List.mem_of_find?_eq_some h)
    unfold eliminateWith
    split
    · change (addRows x.1.tail pivot.1.tail).length ≤ m
      rw [addRows_length, max_le_iff]
      exact ⟨(tail_le _).trans (bounded x inside), (tail_le _).trans pivotWidth⟩
    · exact (tail_le x.1).trans (bounded x inside)

def step (s : List Row × Bool) : List Row := eliminate s.1

@[fun_prop] theorem step_poly : Poly step := eliminate_poly.comp Poly.fst

theorem fold_count (fuel : Word) (rows : List Row) :
    (fuel.foldl (fun s b => step (s, b)) rows).length = rows.length := by
  induction fuel generalizing rows with
  | nil => rfl
  | cons b fuel ih => rw [List.foldl_cons, ih, step, eliminate_length]

theorem fold_width (fuel : Word) (rows : List Row) (m : ℕ) (bounded : ∀ r ∈ rows, r.1.length ≤ m) :
    ∀ r ∈ fuel.foldl (fun s b => step (s, b)) rows, r.1.length ≤ m := by
  induction fuel generalizing rows with
  | nil => exact bounded
  | cons b fuel ih => exact ih (eliminate rows) (eliminate_width rows m bounded)

theorem row_encoding_length (r : Row) : (enc r).length = 6 * r.1.length + 2 := by
  change (encodePair (encodeList encodeBool) encodeBool r).length = _
  simp only [encodePair_length, booleanList_encoding_length]
  have one : ∀ b : Bool, (encodeBool b).length = 1 := by decide
  rw [one]
  omega

theorem rows_encoding_bound (rows : List Row) (m : ℕ) (bounded : ∀ r ∈ rows, r.1.length ≤ m) :
    (enc rows).length ≤ rows.length * (12 * m + 5) := by
  induction rows with
  | nil => simp [show (enc ([] : List Row)) = [] from rfl]
  | cons r rows ih =>
    change (encodeList enc (r :: rows)).length ≤ _
    rw [EncodedList.cons_length, row_encoding_length, List.length_cons, Nat.add_mul, one_mul]
    have head := bounded r List.mem_cons_self
    have tail := ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx))
    change (encodeList enc rows).length ≤ _ at tail
    omega

theorem row_width_le (rows : List Row) (r : Row) (inside : r ∈ rows) : r.1.length ≤ (enc rows).length := by
  induction rows with
  | nil => cases inside
  | cons x xs ih =>
    change r.1.length ≤ (encodeList enc (x :: xs)).length
    rw [EncodedList.cons_length, row_encoding_length]
    rcases List.mem_cons.mp inside with rfl | member
    · omega
    · have remaining := ih member
      change _ ≤ (encodeList enc xs).length at remaining
      omega

private noncomputable def foldBound : Polynomial ℕ := X * (12 * X + 5)

theorem bounded_fold (fuel : Word) (rows : List Row) (pre suf : Word) (_ : fuel = pre ++ suf) :
    (enc (pre.foldl (fun s b => step (s, b)) rows)).length ≤ foldBound.eval (encodePair (encodeList encodeBool) enc (fuel, rows)).length := by
  let n := (encodePair (encodeList encodeBool) enc (fuel, rows)).length
  have nRows : (enc rows).length ≤ n := by
    simp only [n, encodePair_length]
    omega
  have allWidths (r : Row) (inside : r ∈ rows) := (row_width_le rows r inside).trans nRows
  have iter := rows_encoding_bound _ n (fold_width pre rows n allWidths)
  rw [fold_count] at iter
  have cnt : rows.length ≤ n := (EncodedList.length_le enc rows).trans nRows
  change _ ≤ foldBound.eval n
  simp only [foldBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X]
  exact iter.trans (Nat.mul_le_mul_right _ cnt)

@[fun_prop] theorem iterate_poly : Poly (fun x : Word × List Row => x.1.foldl (fun s b => step (s, b)) x.2) :=
  ⟨step_poly.program.listFold false foldBound bounded_fold⟩

theorem run_fold (fuel : Word) (rows : List Row) :
    run fuel.length rows = (fuel.foldl (fun s b => step (s, b)) rows).all (fun r => !r.2) := by
  induction fuel generalizing rows with
  | nil => rfl
  | cons b fuel ih => exact ih (eliminate rows)

@[fun_prop] theorem run_poly : Poly (fun x : Word × List Row => run x.1.length x.2) := by
  have test : Poly (fun x : (Word × List Row) × Row => !x.2.2) := by fun_prop
  have proc := list_all_poly (p := fun (_ : Word × List Row) r => !r.2) test iterate_poly
  exact ⟨proc.program.congr _ (fun ⟨fuel, rows⟩ => (run_fold fuel rows).symm)⟩

end RSGPaper.EIGLinearRuntime

end

-- From Work_EIGNumericBits
section

set_option autoImplicit false

namespace RSGPaper.EIGNumericBits

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime

theorem testBit_value (xs : List Bool) (i : ℕ) : (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    cases i with
    | zero =>
      rw [Word.value_cons, Nat.testBit_zero]
      cases b <;> simp
    | succ i =>
      rw [Word.value_cons, Nat.testBit_succ]
      have divided : (b.toNat + 2 * Word.value xs) / 2 = Word.value xs := by
        have bound : b.toNat ≤ 1 := by cases b <;> decide
        omega
      rw [divided, ih i]
      rfl

theorem testBit_bits (n i : ℕ) : n.testBit i = n.bits[i]?.getD false := by
  simpa only [Word.value_bits] using testBit_value n.bits i

@[fun_prop] theorem testBit_poly : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  let p := Poly.list_getD_comp false (RSGPaper.VIGSATParser.bits_poly.comp Poly.fst) Poly.snd
  exact ⟨p.program.congr _ (fun x => (testBit_bits x.1 x.2).symm)⟩

@[fun_prop] theorem testBit_comp {C : Type} [Coding C] {a b : C → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun c => (a c).testBit (b c)) := testBit_poly.comp (ha.pair hb)

theorem getAddRows (xs ys : List Bool) (i : ℕ) :
    (EIGLinearSolve.addRows xs ys)[i]?.getD false = (xs[i]?.getD false ^^ ys[i]?.getD false) := by
  induction xs generalizing ys i with
  | nil => simp [EIGLinearSolve.addRows]
  | cons x xs ih =>
    cases ys with
    | nil => simp [EIGLinearSolve.addRows]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

theorem xor_value (a b : ℕ) : Word.value (EIGLinearSolve.addRows a.bits b.bits) = (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_value, getAddRows, Nat.testBit_xor, ← testBit_bits, ← testBit_bits]

@[fun_prop] theorem xorNat_poly : Poly (fun x : ℕ × ℕ => (x.1 ^^^ x.2)) := by
  have bits := RSGPaper.VIGSATParser.bits_poly
  have compute := bits_value_poly.comp (EIGLinearRuntime.addRows_poly.comp ((bits.comp Poly.fst).pair (bits.comp Poly.snd)))
  exact ⟨compute.program.congr _ (fun x => xor_value x.1 x.2)⟩

@[fun_prop] theorem xorNat_comp {C : Type} [Coding C] {a b : C → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x ^^^ b x) := xorNat_poly.comp (ha.pair hb)

end RSGPaper.EIGNumericBits

end

-- From Work_EIGRawPositions
section

set_option autoImplicit false

namespace RSGPaper.EIGRawPositions

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGNumericBits EIGNumericRuntime
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem firstBit_poly : Poly (fun x : ℕ × ℕ => firstBit x.1 x.2) := testBit_poly

@[fun_prop] theorem secondBit_poly : Poly (fun x : ℕ × ℕ × ℕ => secondBit x.1 x.2.1 x.2.2) := by
  unfold secondBit
  exact testBit_comp (a := fun x : ℕ × ℕ × ℕ => x.2.1) (b := fun x => x.1 + x.2.2) (by fun_prop) (by fun_prop)

@[fun_prop] theorem powerAt_poly : Poly (fun x : List Bool × ℕ => powerAt x.1 x.2) := powerOfTwo_poly.comp parser_take_poly

end RSGPaper.EIGRawPositions

end

-- From Work_EIGRawCoefficients
section

set_option autoImplicit false

namespace RSGPaper.EIGRawCoefficients

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime EIGNumericBits
open EIGRawPositions EIGRawShape EIGRawData
open VIGSATParser (Clauses toFormula list_all_poly)
open scoped BigOperators

@[fun_prop] theorem cubeBudget_poly : Poly cubeBudget := by unfold cubeBudget; fun_prop

@[fun_prop] theorem corners_poly : Poly corners := by
  apply range_poly (fuel := cubeBudget) cubeBudget_poly (powerOfTwo_poly.comp positionFuel_poly)
  intro cs
  simpa only [powerOfTwo_value, cubeBudget, scaleTwo_length, budgetPower_length, List.length_cons,
    List.length_map, show 2 ^ 5 = (32 : ℕ) by decide] using EIGRawBounds.binary_position_bound cs

@[fun_prop] theorem xorSum_poly : Poly xorSum := by
  let fold := EIGLinearRuntime.xor_poly.program.listFoldLinear false 0 (by
    intro b a
    change (encodeBool (b ^^ a)).length ≤ (encodeBool b).length
    cases a <;> cases b <;> decide)
  let initial := (PolyProgram.identity (encodeList encodeBool)).fanout
    (PolyProgram.constant (encodeList encodeBool) encodeBool false)
  exact ⟨initial.comp fold⟩

@[fun_prop] theorem incidence_poly : Poly (fun x : Clauses × ℕ => incidence x.1 x.2) := by
  unfold incidence
  fun_prop

@[fun_prop] theorem pairSupport_poly : Poly (fun x : ℕ × ℕ × ℕ × ℕ => pairSupport x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold pairSupport
  have bit : Poly (fun x : ℕ × ℕ × ℕ × ℕ => (x.2.2.1 : ℕ).testBit x.2.2.2) := testBit_poly.comp (by fun_prop)
  fun_prop

@[fun_prop] theorem support_poly : Poly (fun x : List Bool × ℕ × ℕ => support x.1 x.2.1 x.2.2) := by
  unfold support
  apply list_all_poly (p := fun (x : List Bool × ℕ × ℕ) i => pairSupport x.1.length x.2.1 x.2.2 i)
  · exact pairSupport_poly.comp (g := fun x : (List Bool × ℕ × ℕ) × ℕ => (x.1.1.length, x.1.2.1, x.1.2.2, x.2)) (by fun_prop)
  · exact Poly.list_indices.comp Poly.fst

@[fun_prop] theorem coefficient_poly : Poly (fun x : Clauses × ℕ => coefficient x.1 x.2) := by
  unfold coefficient
  fun_prop

end RSGPaper.EIGRawCoefficients

end

-- From Work_EIGSparseEquations
section

set_option autoImplicit false

namespace RSGPaper.EIGSparseEquations

open OAI.MetricKMedian.Binary.Automatic
open EIGRawCoefficients

@[fun_prop] theorem coefficient_poly : Poly (fun x : List ℕ × ℕ => coefficient x.1 x.2) := by
  unfold coefficient
  fun_prop

@[fun_prop] theorem dense_poly : Poly (fun x : List Bool × SparseRow => dense x.1 x.2) := by
  unfold dense
  have visit : Poly (fun x : (List Bool × SparseRow) × ℕ => coefficient x.1.2.1 x.2) :=
    coefficient_poly.comp (g := fun x : (List Bool × SparseRow) × ℕ => (x.1.2.1, x.2)) (by fun_prop)
  have coefficients := Poly.list_map (f := fun (x : List Bool × SparseRow) i => coefficient x.2.1 i)
    visit (Poly.list_indices.comp Poly.fst)
  exact coefficients.pair (Poly.snd.comp Poly.snd)

@[fun_prop] theorem run_poly : Poly (fun x : List Bool × List SparseRow => run x.1 x.2) := by
  have mapRows : Poly (fun x : List Bool × List SparseRow => x.2.map (dense x.1)) :=
    Poly.list_map (f := fun x r => dense x.1 r) (dense_poly.comp ((Poly.fst.comp Poly.fst).pair Poly.snd)) Poly.snd
  exact EIGLinearRuntime.run_poly.comp (Poly.fst.pair mapRows)

end RSGPaper.EIGSparseEquations

end

-- From Work_EIGRawWires
section

set_option autoImplicit false

namespace RSGPaper.EIGRawWires

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGRawGates EIGRawShape EIGRawData EIGNumericRuntime EIGRawPositions
open VIGSATParser (Clauses)

@[fun_prop] theorem zeroes_poly : Poly zeroes := by unfold zeroes; fun_prop
@[fun_prop] theorem oneVector_poly : Poly (fun x : List Bool × ℕ => oneVector x.1 x.2) := by
  unfold oneVector
  apply Poly.list_map (f := fun (x : List Bool × ℕ) i => decide (i = x.2))
  · fun_prop
  · exact Poly.list_indices.comp Poly.fst
@[fun_prop] theorem basis_poly : Poly (fun x : List Bool × Coordinate => basis x.1 x.2) := by unfold basis; fun_prop

@[fun_prop] theorem mask_poly : Poly mask := bits_value_poly.comp (Poly.list_append.comp (Poly.identity.pair Poly.identity))

@[fun_prop] theorem prefixCode_poly : Poly (fun x : List Bool × ℕ => prefixCode x.1 x.2) := by
  unfold prefixCode
  apply mask_poly.comp
  apply Poly.list_map (f := fun (x : List Bool × ℕ) i => decide (i ≤ x.2))
  · fun_prop
  · exact Poly.list_indices.comp Poly.fst
@[fun_prop] theorem rowCode_poly : Poly (fun x : List Bool × ℕ × ℕ => rowCode x.1 x.2.1 x.2.2) := by unfold rowCode; fun_prop
@[fun_prop] theorem signCode_poly : Poly signCode := by unfold signCode; fun_prop

@[fun_prop] theorem coordinates_poly : Poly coordinates := by unfold coordinates; fun_prop

@[fun_prop] theorem rawMarker_poly : Poly (fun x : List Bool × Coordinate => rawMarker x.1 x.2) := by unfold rawMarker; fun_prop
@[fun_prop] theorem rawAddress_poly : Poly (fun x : List Bool × Coordinate × Coordinate => rawAddress x.1 x.2.1 x.2.2) := by
  unfold rawAddress positionSlot
  have side : Poly (Bool.toNat : Bool → ℕ) := by
    have b : Poly (fun x : Bool => if x then (1 : ℕ) else 0) := by fun_prop
    exact ⟨b.program.congr _ (fun x => by cases x <;> rfl)⟩
  have t : Poly (fun x : List Bool × Coordinate × Coordinate => x.2.2.2.toNat) := side.comp (by fun_prop)
  fun_prop

@[fun_prop] theorem rawCopy_poly : Poly (fun x : List Bool × ℕ × ℕ => rawCopy x.1 x.2.1 x.2.2) := by unfold rawCopy literalSlot; fun_prop
@[fun_prop] theorem rawRow_poly : Poly (fun x : List Bool × ℕ × ℕ => rawRow x.1 x.2.1 x.2.2) := by unfold rawRow; fun_prop
@[fun_prop] theorem rawSign_poly : Poly rawSign := by unfold rawSign; fun_prop

@[fun_prop] theorem wireCodes_poly : Poly wireCodes := by
  unfold wireCodes
  let pos := positionFuel
  let length (cs : Clauses) := (literalFuel cs).length
  have ds : Poly (fun cs => coordinates (pos cs)) := coordinates_poly.comp positionFuel_poly
  have markers : Poly (fun cs => (coordinates (pos cs)).map (rawMarker (pos cs))) :=
    Poly.list_map (f := fun cs j => rawMarker (pos cs) j)
      (rawMarker_poly.comp ((positionFuel_poly.comp Poly.fst).pair Poly.snd)) ds
  have both : Poly (fun x : (Clauses × Coordinate) × Coordinate => (pos x.1.1, x.1.2, x.2)) :=
    ((positionFuel_poly.comp Poly.fst).comp Poly.fst).pair ((Poly.snd.comp Poly.fst).pair Poly.snd)
  have addresses : Poly (fun cs => (coordinates (pos cs)).flatMap (fun j => (coordinates (pos cs)).map (rawAddress (pos cs) j))) :=
    Poly.list_flatMap (f := fun cs j => (coordinates (pos cs)).map (rawAddress (pos cs) j))
      (Poly.list_map (f := fun (x : Clauses × Coordinate) i => rawAddress (pos x.1) x.2 i)
        (rawAddress_poly.comp both) (ds.comp Poly.fst)) ds
  have layout : Poly (fun x : Clauses × ℕ => (pos x.1, length x.1, x.2)) :=
    (positionFuel_poly.comp Poly.fst).pair ((Poly.list_length.comp literalFuel_poly |>.comp Poly.fst).pair Poly.snd)
  have copies : Poly (fun cs => (List.range (length cs)).map (rawCopy (pos cs) (length cs))) :=
    Poly.list_map (f := fun cs i => rawCopy (pos cs) (length cs) i) (rawCopy_poly.comp layout)
      (Poly.list_indices.comp literalFuel_poly)
  have rows : Poly (fun cs => (List.range (rowFuel cs).length).map (rawRow (pos cs) (length cs))) :=
    Poly.list_map (f := fun cs i => rawRow (pos cs) (length cs) i) (rawRow_poly.comp layout)
      (Poly.list_indices.comp rowFuel_poly)
  have signs : Poly (fun cs => [rawSign (pos cs)]) := Poly.list_cons.comp
    ((rawSign_poly.comp positionFuel_poly).pair (OAI.MetricKMedian.Binary.Automatic.Poly.const []))
  let compiled := Poly.list_append.comp (markers.pair (Poly.list_append.comp (addresses.pair
    (Poly.list_append.comp (copies.pair (Poly.list_append.comp (rows.pair signs)))))))
  exact ⟨compiled.program.congr _ (fun x => by simp only [pos, length, List.append_assoc])⟩

end RSGPaper.EIGRawWires

end

-- From Work_EIGRawKernel
section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.EIGRawKernel

open OAI.MetricKMedian.Binary.Automatic
open EIGRawData EIGRawShape EIGRawBounds EIGRawGates EIGRawWires EIGSparseEquations
open EIGNumericRuntime EIGNumericBits
open VIGSATParser (Clauses)

theorem tapFuel_length (cs : Clauses) : (tapFuel cs).length = tapWidth cs := by
  simp [tapFuel, tapWidth, copies_length, Nat.mul_comm]

@[fun_prop] theorem column_poly : Poly (fun x : Clauses × ℕ × ℕ => column x.1 x.2.1 x.2.2) := by unfold column; fun_prop
@[fun_prop] theorem shiftSite_poly : Poly (fun x : ℕ × ℕ => shiftSite x.1 x.2) := by unfold shiftSite; fun_prop
@[fun_prop] theorem wireRow_poly : Poly (fun x : Clauses × ℕ × WireCode => wireRow x.1 x.2.1 x.2.2) := by unfold wireRow; fun_prop

@[fun_prop] theorem shared_poly : Poly shared := by
  have fuel : Poly (fun cs : Clauses => copies 5 (positionFuel cs) ++ copies 4 (literalFuel cs) ++
      copies 2 (false :: positionFuel cs) ++ copies 3 (false :: literalFuel cs) ++ List.replicate 19 false) := by
    fun_prop
  have words : Poly (fun cs : Clauses => List.range (wordWidth cs)) :=
    range_poly fuel wordWidth_poly (by
      intro cs
      simp [wordWidth, EIGGridCircuit.Width, copies_length]
      omega)
  have flags : Poly (fun cs : Clauses => (List.range (checks cs).length).map (fun j => lowIndex cs + 2 + j)) :=
    Poly.list_map (f := fun cs j => lowIndex cs + 2 + j) (by fun_prop) (Poly.list_indices.comp checks_poly)
  have both : Poly (fun cs : Clauses => [lowIndex cs, lowIndex cs + 1]) := by fun_prop
  exact Poly.list_append.comp ((Poly.list_append.comp (words.pair both)).pair flags)

@[fun_prop] theorem sharedRow_poly : Poly (fun x : Clauses × ℕ × ℕ => sharedRow x.1 x.2.1 x.2.2) := by unfold sharedRow; fun_prop
@[fun_prop] theorem tapOffset_poly : Poly (fun x : Clauses × ℕ => tapOffset x.1 x.2) := by unfold tapOffset; fun_prop
@[fun_prop] theorem tapRow_poly : Poly (fun x : Clauses × ℕ × ℕ => tapRow x.1 x.2.1 x.2.2) := by unfold tapRow; fun_prop
@[fun_prop] theorem tapFuel_poly : Poly tapFuel := by unfold tapFuel; fun_prop
@[fun_prop] theorem tapCodes_poly : Poly tapCodes := Poly.list_indices.comp tapFuel_poly
@[fun_prop] theorem parityRow_poly : Poly (fun x : Clauses × ℕ => parityRow x.1 x.2) := by unfold parityRow; fun_prop
@[fun_prop] theorem fixedRows_poly : Poly (fun x : Clauses × ℕ × ℕ => fixedRows x.1 x.2.1 x.2.2) := by
  unfold fixedRows fieldCount
  exact Poly.list_map (f := fun (x : Clauses × ℕ × ℕ) f => ([column x.1 x.2.1 f], x.2.2.testBit f))
    (by fun_prop) (Poly.list_indices.comp (fieldFuel_poly.comp Poly.fst))

private theorem rowBlock_poly {A : Type} [Coding A] [Inhabited A] {is : Clauses → List ℕ} {xs : Clauses → List A}
    {f : Clauses → ℕ → A → SparseRow} (hi : Poly is) (hx : Poly xs)
    (hf : Poly (fun x : Clauses × ℕ × A => f x.1 x.2.1 x.2.2)) :
    Poly (fun cs => (is cs).flatMap (fun i => (xs cs).map (f cs i))) := by
  apply Poly.list_flatMap (f := fun cs i => (xs cs).map (f cs i))
  · apply Poly.list_map (f := fun (x : Clauses × ℕ) e => f x.1 x.2 e)
    · exact hf.comp ((Poly.fst.comp Poly.fst).pair ((Poly.snd.comp Poly.fst).pair Poly.snd))
    · exact hx.comp Poly.fst
  · exact hi

@[fun_prop] theorem kernelRows_poly : Poly kernelRows := by
  have shared := rowBlock_poly positionCodes_poly shared_poly sharedRow_poly
  have wires := rowBlock_poly siteCodes_poly wireCodes_poly wireRow_poly
  have taps := rowBlock_poly siteCodes_poly tapCodes_poly tapRow_poly
  have parities := Poly.list_map (f := parityRow)
    (parityRow_poly.comp (Poly.fst.pair Poly.snd)) siteCodes_poly
  exact Poly.list_append.comp ((Poly.list_append.comp ((Poly.list_append.comp (shared.pair wires)).pair taps)).pair parities)

@[fun_prop] theorem columnFuel_poly : Poly columnFuel := by
  unfold columnFuel
  exact Poly.list_map (f := fun _ (_ : ℕ) => false) (OAI.MetricKMedian.Binary.Automatic.Poly.const false) kernelCodes_poly

@[fun_prop] theorem localMembership_poly : Poly (fun x : Clauses × ℕ × ℕ => localMembership x.1 x.2.1 x.2.2) := by
  unfold localMembership
  fun_prop

@[fun_prop] theorem pairMembership_poly : Poly (fun x : Clauses × ℕ × ℕ × ℕ × ℕ => pairMembership x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold pairMembership
  fun_prop

end RSGPaper.EIGRawKernel

end

-- From Work_EIGRawLabelOps
section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.EIGRawLabelOps

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGRawGates EIGRawShape
open EIGNumericRuntime EIGNumericBits
open VIGSATParser (Clauses toFormula)

@[fun_prop] theorem evaluateGate_poly : Poly (fun x : ℕ × ℕ × GateCode => evaluateGate x.1 x.2.1 x.2.2) := by
  unfold evaluateGate
  fun_prop

@[fun_prop] theorem evalOutput_poly : Poly (fun x : ℕ × ℕ => evalOutput x.1 x.2) := by
  unfold evalOutput
  fun_prop

@[fun_prop] theorem flagCorrection_poly : Poly (fun x : Clauses × ℕ × ℕ × ℕ => flagCorrection x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold flagCorrection
  fun_prop

@[fun_prop] theorem mulBit_poly : Poly (fun x : Clauses × ℕ × ℕ × ℕ => mulBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold mulBit
  fun_prop

@[fun_prop] theorem invBit_poly : Poly (fun x : Clauses × ℕ × ℕ => invBit x.1 x.2.1 x.2.2) := by
  unfold invBit
  fun_prop

@[fun_prop] theorem times_poly : Poly (fun x : Clauses × ℕ × ℕ => times x.1 x.2.1 x.2.2) := by
  unfold times fieldCount
  apply bits_value_poly.comp
  apply Poly.list_map (f := fun (x : Clauses × ℕ × ℕ) i => mulBit x.1 x.2.1 x.2.2 i)
  · exact mulBit_poly.comp ((by fun_prop : Poly (fun x : (Clauses × ℕ × ℕ) × ℕ => x.1.1)).pair
      ((by fun_prop : Poly (fun x : (Clauses × ℕ × ℕ) × ℕ => x.1.2.1)).pair
        ((by fun_prop : Poly (fun x : (Clauses × ℕ × ℕ) × ℕ => x.1.2.2)).pair Poly.snd)))
  · exact Poly.list_indices.comp (fieldFuel_poly.comp Poly.fst)

@[fun_prop] theorem inverse_poly : Poly (fun x : Clauses × ℕ => inverse x.1 x.2) := by
  unfold inverse fieldCount
  apply bits_value_poly.comp
  exact Poly.list_map (f := fun (x : Clauses × ℕ) i => invBit x.1 x.2 i)
    (invBit_poly.comp ((Poly.fst.comp Poly.fst).pair ((Poly.snd.comp Poly.fst).pair Poly.snd)))
    (Poly.list_indices.comp (fieldFuel_poly.comp Poly.fst))

end RSGPaper.EIGRawLabelOps

end

-- From Work_EIGRawBasisTaps
section

set_option autoImplicit false

namespace RSGPaper.EIGRawBasisTaps

open OAI.MetricKMedian.Binary.Automatic
open EIGRawCoefficients EIGRawData EIGRawShape EIGRawPositions EIGNumericBits
open VIGSATParser (Clauses toFormula list_all_poly boolEq_poly)
open scoped BigOperators

@[fun_prop] theorem originPair_poly : Poly (fun x : ℕ × ℕ × ℕ => originPair x.1 x.2.1 x.2.2) := by
  unfold originPair
  fun_prop

@[fun_prop] theorem supportAt_poly : Poly (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => supportAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold supportAt
  fun_prop

@[fun_prop] theorem supportExcept_poly : Poly (fun x : List Bool × ℕ × ℕ × ℕ => supportExcept x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold supportExcept
  apply list_all_poly (p := fun (x : List Bool × ℕ × ℕ × ℕ) i => supportAt x.1.length x.2.1 x.2.2.1 x.2.2.2 i)
  · exact supportAt_poly.comp (g := fun x : (List Bool × ℕ × ℕ × ℕ) × ℕ =>
      (x.1.1.length, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2)) (by fun_prop)
  · exact Poly.list_indices.comp Poly.fst

@[fun_prop] theorem rawTerm_poly : Poly (fun x : Clauses × ℕ × ℕ × Bool × ℕ => rawTerm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold rawTerm
  fun_prop

@[fun_prop] theorem basisCoefficient_poly : Poly (fun x : Clauses × ℕ × ℕ × Bool => basisCoefficient x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold basisCoefficient
  apply xorSum_poly.comp
  apply Poly.list_map (f := fun (x : Clauses × ℕ × ℕ × Bool) c => rawTerm x.1 x.2.1 x.2.2.1 x.2.2.2 c)
  · exact rawTerm_poly.comp (g := fun x : (Clauses × ℕ × ℕ × Bool) × ℕ =>
      (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2)) (by fun_prop)
  · exact corners_poly.comp Poly.fst

end RSGPaper.EIGRawBasisTaps

end

-- From Work_EIGRawTaps
section

set_option autoImplicit false

namespace RSGPaper.EIGRawTaps

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial
open EIGRawShape EIGRawData EIGRawWires EIGRawBasisTaps EIGNumericRuntime EIGNumericBits
open VIGSATParser (Clauses)

@[fun_prop] theorem drawnBit_poly : Poly (fun x : ℕ × ℕ × Coordinate => drawnBit x.1 x.2.1 x.2.2) := by
  unfold drawnBit
  fun_prop

@[fun_prop] theorem advance_poly : Poly advance := by
  unfold advance
  dsimp only
  fun_prop

theorem advance_context (s : State) (d : Coordinate) : (advance (s, d)).1 = s.1 := by
  unfold advance
  dsimp only
  split <;> rfl

theorem advance_width (s : State) (d : Coordinate) (w : ℕ)
    (prior : s.2.1.bits.length ≤ w) (modulus : (s.1.2.2.2 + 1).bits.length ≤ w) :
    (advance (s, d)).2.1.bits.length ≤ w := by
  unfold advance
  dsimp only
  split
  · have h : (s.2.1 ^^^ basis (positionFuel s.1.1) d) % (s.1.2.2.2 + 1) < s.1.2.2.2 + 1 :=
      Nat.mod_lt _ (Nat.succ_pos _)
    exact (NatBinary.length_mono h.le).trans modulus
  · exact prior

theorem fold_context (l : List Coordinate) (s : State) :
    (l.foldl (fun s d => advance (s, d)) s).1 = s.1 := by
  induction l generalizing s with
  | nil => rfl
  | cons d l ih => rw [List.foldl_cons, ih, advance_context]

theorem fold_width (l : List Coordinate) (s : State) (w : ℕ)
    (initial : s.2.1.bits.length ≤ w) (modulus : (s.1.2.2.2 + 1).bits.length ≤ w) :
    (l.foldl (fun s d => advance (s, d)) s).2.1.bits.length ≤ w := by
  induction l generalizing s with
  | nil => exact initial
  | cons d l ih =>
    have bound : ((advance (s, d)).1.2.2.2 + 1).bits.length ≤ w := by rwa [advance_context]
    exact ih (advance (s, d)) (advance_width s d w initial modulus) bound

theorem state_length (s : State) : (enc s).length = 2 * (enc s.1).length + 2 * s.2.1.bits.length + 3 := by
  change (encodePair enc (encodePair Nat.bits encodeBool) s).length = _
  simp only [encodePair_length]
  have one : ∀ b : Bool, (encodeBool b).length = 1 := by decide
  rw [one]
  omega

private noncomputable def iterationBound : Polynomial ℕ := 4 * X + 7

theorem iteration_size (as : List Coordinate) (s : State) (pre suf : List Coordinate) (_ : as = pre ++ suf) :
    (enc (pre.foldl (fun z d => advance (z, d)) s)).length ≤
      iterationBound.eval (encodePair (encodeList enc) enc (as, s)).length := by
  let n := (encodePair (encodeList enc) enc (as, s)).length
  have ns : (enc s).length ≤ n := by simp only [n, encodePair_length]; omega
  have context : (enc s.1).length ≤ n := by rw [state_length] at ns; omega
  have initial : s.2.1.bits.length ≤ n + 2 := by rw [state_length] at ns; omega
  have last : s.1.2.2.2.bits.length ≤ (enc s.1).length := by
    change _ ≤ (encodePair enc (encodePair Nat.bits (encodePair Nat.bits Nat.bits)) s.1).length
    simp only [encodePair_length]
    omega
  have limit : (s.1.2.2.2 + 1).bits.length ≤ n + 2 := by
    have h := NatBinary.add_length s.1.2.2.2 1
    have one : (1 : ℕ).bits.length = 1 := rfl
    rw [one] at h
    omega
  have all := fold_width pre s (n + 2) initial limit
  rw [state_length, fold_context]
  change _ ≤ iterationBound.eval n
  simp only [iterationBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

@[fun_prop] theorem iterate_poly : Poly (fun x : List Coordinate × State => x.1.foldl (fun z d => advance (z, d)) x.2) :=
  ⟨advance_poly.program.listFold (0, false) iterationBound iteration_size⟩

@[fun_prop] theorem pathDirections_poly : Poly pathDirections := by unfold pathDirections; fun_prop

@[fun_prop] theorem reverse_poly : Poly (List.reverse : List Coordinate → List Coordinate) :=
  ⟨PolyProgram.listReverse enc (0, false)⟩

@[fun_prop] theorem tapValue_poly : Poly (fun x : Clauses × ℕ × ℕ => tapValue x.1 x.2.1 x.2.2) := by
  unfold tapValue
  have inputs : Poly (fun x : Clauses × ℕ × ℕ =>
    (((pathDirections (positionFuel x.1)).reverse, ((x.1, x.2.2, x.2.1, positionCount x.1 - 1), 0, false)) : List Coordinate × State)) := by
    fun_prop
  exact (Poly.snd.comp Poly.snd).comp (iterate_poly.comp inputs)

end RSGPaper.EIGRawTaps

end

-- From Work_EIGRawCorrection
section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.EIGRawCorrection

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGRawKernel EIGRawLabelOps EIGRawShape EIGRawTaps
open EIGNumericRuntime EIGNumericBits
open VIGSATParser (Clauses)

theorem centralBit_poly {C : Type} [Coding C] {cs : C → Clauses} {low high : C → Bool} {tap : C → ℕ → Bool}
    (hcs : Poly cs) (hl : Poly low) (hh : Poly high) (ht : Poly (fun x : C × ℕ => tap x.1 x.2)) :
    Poly (fun x : C × ℕ => centralBit (cs x.1) (low x.1) (high x.1) (tap x.1) x.2) := by
  unfold centralBit
  have c : Poly (fun x : C × ℕ => cs x.1) := hcs.comp Poly.fst
  have b : Poly (fun x : C × ℕ => lowIndex (cs x.1)) := lowIndex_poly.comp c
  have w : Poly (fun x : C × ℕ => wordWidth (cs x.1)) := wordWidth_poly.comp c
  have input : Poly (fun x : C × ℕ => tap x.1 (x.2 - wordWidth (cs x.1))) :=
    ht.comp (Poly.fst.pair (Poly.nat_sub.comp (Poly.snd.pair w)))
  exact Poly.ite (Poly.nat_eq_comp Poly.snd b) (hl.comp Poly.fst)
    (Poly.ite (Poly.nat_eq_comp Poly.snd (Poly.nat_add.comp (b.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))))
      (hh.comp Poly.fst) (Poly.ite (Poly.bool_and.comp ((Poly.nat_le_comp w Poly.snd).pair
        (Poly.nat_lt_comp Poly.snd b))) input (OAI.MetricKMedian.Binary.Automatic.Poly.const false)))

theorem centralCode_poly {C : Type} [Coding C] {cs : C → Clauses} {low high : C → Bool} {tap : C → ℕ → Bool}
    (hcs : Poly cs) (hl : Poly low) (hh : Poly high) (ht : Poly (fun x : C × ℕ => tap x.1 x.2)) :
    Poly (fun x => centralCode (cs x) (low x) (high x) (tap x)) := by
  unfold centralCode fieldCount
  exact bits_value_poly.comp (Poly.list_map (f := fun x i => centralBit (cs x) (low x) (high x) (tap x) i)
    (centralBit_poly hcs hl hh ht) (Poly.list_indices.comp (fieldFuel_poly.comp hcs)))

@[fun_prop] theorem baseCode_poly : Poly (fun x : Clauses × ℕ × ℕ × Bool => baseCode x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold baseCode
  let before (x : BaseInput) := EIGRawCoefficients.coefficient x.1 x.2.2.1
  let after (x : BaseInput) := EIGRawCoefficients.coefficient x.1 (x.2.2.1 ^^^ x.2.1)
  have hbefore : Poly before := by unfold before; fun_prop
  have hafter : Poly after := by unfold after; fun_prop
  have taps : Poly (fun x : BaseInput × ℕ => tapValue x.1.1 x.1.2.1 (x.1.2.2.1 ^^^ tapOffset x.1.1 x.2)) := by fun_prop
  exact Poly.ite (by fun_prop) (centralCode_poly Poly.fst (EIGLinearRuntime.xor_comp hafter hbefore)
    (Poly.bool_and.comp ((Poly.bool_not.comp hafter).pair hbefore)) taps)
    (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)

@[fun_prop] theorem swapCode_poly : Poly (fun x : Clauses × ℕ × Bool => swapCode x.1 x.2.1 x.2.2) := by
  unfold swapCode
  have fill : Poly (fun x : Clauses × ℕ × Bool =>
      centralCode x.1 false (EIGRawCoefficients.coefficient x.1 x.2.1) (fun _ => false)) :=
    centralCode_poly Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.const false)
      (by fun_prop) (OAI.MetricKMedian.Binary.Automatic.Poly.const false)
  exact Poly.ite (by fun_prop) fill (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)

@[fun_prop] theorem correction_poly : Poly (fun x : Clauses × ℕ × Bool × ℕ => correction x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold correction
  fun_prop

end RSGPaper.EIGRawCorrection

end

-- From Work_EIGRawPin
section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.EIGRawPin

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGRawShape EIGRawGates EIGRawLabelOps EIGRawCoefficients EIGNumericRuntime
open EIGGridCircuit
open VIGSATParser (Clauses toFormula)

@[fun_prop] theorem fixedPin_poly : Poly (fun x : Bool × ℕ => fixedPin x.1 x.2) := by unfold fixedPin; fun_prop

@[fun_prop] theorem pinBit_poly : Poly (fun x : ℕ × ℕ × Bool × ℕ => pinBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold pinBit positionChain literalChain literalSlot
  fun_prop

@[fun_prop] theorem pinCode_poly : Poly pinCode := by
  unfold pinCode fieldCount
  apply bits_value_poly.comp
  apply Poly.list_map (f := fun cs f => pinBit (EIGRawData.positionFuel cs).length (literalFuel cs).length (coefficient cs 0) f)
  · exact pinBit_poly.comp (g := fun x : Clauses × ℕ =>
      ((EIGRawData.positionFuel x.1).length, (literalFuel x.1).length, coefficient x.1 0, x.2)) (by fun_prop)
  · exact Poly.list_indices.comp fieldFuel_poly

end RSGPaper.EIGRawPin

end

-- From Work_EIGRawGraph
section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace RSGPaper.EIGRawGraph

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime
open VIGSATParser (boolEq_poly)

@[simp] theorem pointEq_correct (a b : Point) : pointEq a b = true ↔ a = b := by simp [pointEq, Prod.ext_iff]
@[simp] theorem sideEq_correct (a b : Side) : sideEq a b = true ↔ a = b := by simp [sideEq, Prod.ext_iff]
@[simp] theorem refsEq_correct (a b : Ref) : refsEq a b = true ↔ a = b := by simp [refsEq, Prod.ext_iff]
@[simp] theorem pairEq_correct (a b : PointPair) : pairEq a b = true ↔ a = b := by simp [pairEq, Prod.ext_iff]
@[simp] theorem refPairEq_correct (a b : RefPair) : refPairEq a b = true ↔ a = b := by simp [refPairEq, Prod.ext_iff]
@[simp] theorem vertexEq_correct (a b : Vertex) : vertexEq a b = true ↔ a = b := by simp [vertexEq, Prod.ext_iff]
@[simp] theorem uncoloredEq_correct (a b : Uncolored) : uncoloredEq a b = true ↔ a = b := by simp [uncoloredEq, Prod.ext_iff]

@[fun_prop] theorem pointEq_poly : Poly (fun x : Point × Point => pointEq x.1 x.2) := by unfold pointEq; fun_prop
@[fun_prop] theorem sideEq_poly : Poly (fun x : Side × Side => sideEq x.1 x.2) := by unfold sideEq; fun_prop
@[fun_prop] theorem refsEq_poly : Poly (fun x : Ref × Ref => refsEq x.1 x.2) := by unfold refsEq; fun_prop
@[fun_prop] theorem pairEq_poly : Poly (fun x : PointPair × PointPair => pairEq x.1 x.2) := by unfold pairEq; fun_prop
@[fun_prop] theorem refPairEq_poly : Poly (fun x : RefPair × RefPair => refPairEq x.1 x.2) := by unfold refPairEq; fun_prop
@[fun_prop] theorem vertexEq_poly : Poly (fun x : Vertex × Vertex => vertexEq x.1 x.2) := by unfold vertexEq; fun_prop
@[fun_prop] theorem uncoloredEq_poly : Poly (fun x : Uncolored × Uncolored => uncoloredEq x.1 x.2) := by unfold uncoloredEq; fun_prop

@[fun_prop] theorem difference_poly : Poly (fun x : ℕ × ℕ × ℕ => difference x.1 x.2.1 x.2.2) := by unfold difference; fun_prop

@[fun_prop] theorem refAllowed_poly : Poly refAllowed := by
  have has : Poly (fun d : ℕ => decide (d = 0) || decide (d = 1) || decide (d = 3)) := by fun_prop
  exact ⟨has.program.congr _ (fun d => by simp [refAllowed, Bool.or_assoc])⟩

@[fun_prop] theorem refEdge_poly : Poly (fun x : Ref × Ref => refEdge x.1 x.2) := by unfold refEdge; fun_prop

@[fun_prop] theorem oriented_poly : Poly (fun x : Ref × Ref => oriented x.1 x.2) := by unfold oriented; fun_prop

@[fun_prop] theorem base_poly : Poly (fun x : Vertex × Vertex => base x.1 x.2) := by unfold base; fun_prop
@[fun_prop] theorem reference_poly : Poly (fun x : Vertex × Vertex => reference x.1 x.2) := by unfold reference; fun_prop

@[fun_prop] theorem positivePair_poly : Poly (fun x : Vertex × Vertex => positivePair x.1 x.2) := by unfold positivePair; fun_prop
@[fun_prop] theorem negativePair_poly : Poly (fun x : Vertex × Vertex => negativePair x.1 x.2) := by unfold negativePair; fun_prop

@[fun_prop] theorem refMovesOne_poly : Poly (fun x : RefPair × RefPair => refMovesOne x.1 x.2) := by unfold refMovesOne; fun_prop

section Poly

variable {C : Type} [Coding C]
variable {test : C → PointPair → PointPair → Bool}

@[fun_prop] theorem designated_poly {pin : C → PointPair} (hp : Poly pin)
    (test_poly : Poly (fun x : C × PointPair × PointPair => test x.1 x.2.1 x.2.2)) :
    Poly (fun x : C × Vertex × Vertex => designated (test x.1) (pin x.1) x.2.1 x.2.2) := by
  unfold designated pairMovesOne
  fun_prop

@[fun_prop] theorem ordered_poly
    (test_poly : Poly (fun x : C × PointPair × PointPair => test x.1 x.2.1 x.2.2)) :
    Poly (fun x : C × Vertex × Vertex => ordered (test x.1) x.2.1 x.2.2) := by
  unfold ordered
  fun_prop

@[fun_prop] theorem color_poly {pin : C → PointPair} {orbitals : C → List PointPair}
    (hp : Poly pin) (ho : Poly orbitals)
    (test_poly : Poly (fun x : C × PointPair × PointPair => test x.1 x.2.1 x.2.2)) :
    Poly (fun x : C × Vertex × Vertex => color (test x.1) (pin x.1) (orbitals x.1) x.2.1 x.2.2) := by
  have find : Poly (fun x : C × PointPair => (orbitals x.1).findIdx (test x.1 x.2)) := by
    apply Poly.list_findIdx (f := fun (x : C × PointPair) q => test x.1 x.2 q)
    · exact test_poly.comp (g := fun x : (C × PointPair) × PointPair => (x.1.1, x.1.2, x.2)) (by fun_prop)
    · exact ho.comp Poly.fst
  unfold color
  have forward : Poly (fun x : C × Vertex × Vertex => (x.1, positivePair x.2.1 x.2.2)) := Poly.fst.pair (positivePair_poly.comp Poly.snd)
  have swap : Poly (fun x : C × Vertex × Vertex => (x.1, x.2.2, x.2.1)) := by fun_prop
  have selected : Poly (fun x : C × Vertex × Vertex => (orbitals x.1).findIdx (test x.1 (positivePair x.2.1 x.2.2)) + 4) :=
    Poly.nat_add.comp ((find.comp forward).pair (OAI.MetricKMedian.Binary.Automatic.Poly.const 4))
  exact Poly.ite (base_poly.comp Poly.snd) (OAI.MetricKMedian.Binary.Automatic.Poly.const 1)
    (Poly.ite (reference_poly.comp Poly.snd) (OAI.MetricKMedian.Binary.Automatic.Poly.const 2)
      (Poly.ite (designated_poly hp test_poly) (OAI.MetricKMedian.Binary.Automatic.Poly.const 3)
        (Poly.ite (ordered_poly test_poly) selected
          (Poly.ite ((ordered_poly test_poly).comp swap) (selected.comp swap) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)))))

end Poly

end RSGPaper.EIGRawGraph

end

-- From Work_EIGRawSource
section

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace RSGPaper.EIGRawSource

open OAI.MetricKMedian.Binary.Automatic
open EIGRawKernel EIGRawShape EIGRawBounds
open EIGRawLabelOps EIGRawGraph EIGRawCorrection EIGRawPin
open EIGNumericRuntime (finRange_vals powerOfTwo_value)
open VIGSATParser (Clauses toFormula)

@[fun_prop] theorem plusSite_poly : Poly (fun x : ℕ × ℕ => plusSite x.1 x.2) := by
  unfold plusSite
  fun_prop

@[fun_prop] theorem required_poly : Poly (fun x : Clauses × ℕ × Bool × Point × Point =>
    required x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold required
  fun_prop

@[fun_prop] theorem sourcePair_poly : Poly (fun x : Clauses × (Point × Point) × (Point × Point) =>
    sourcePair x.1 x.2.1 x.2.2) := by
  unfold sourcePair
  fun_prop

@[fun_prop] theorem pairTest_poly : Poly (fun x : Clauses × PointPair × PointPair => pairTest x.1 x.2.1 x.2.2) := by
  unfold pairTest
  fun_prop

@[fun_prop] theorem localCodes_poly : Poly localCodes := by
  unfold localCodes
  apply Poly.list_filter (f := fun cs a => localMembership cs 0 a)
  · exact localMembership_poly.comp (g := fun x : Clauses × ℕ => (x.1, 0, x.2)) (by fun_prop)
  · exact labelCodes_poly

@[fun_prop] theorem points_poly : Poly points :=
  VIGNumericVertices.productList_poly siteCodes_poly localCodes_poly

@[fun_prop] theorem pinPair_poly : Poly pinPair := by
  unfold pinPair
  fun_prop

end RSGPaper.EIGRawSource

end

-- From Work_VIGIndexedStrip
section

namespace RSGPaper.VIGIndexedStrip
open RSGRecognition OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem encode_poly {A C : Type} [Coding A] [Coding C] [Inhabited A]
    {L : C → List A} {adj : C → A → A → Bool}
    (ls : Poly L) (test : Poly (fun p : C × A × A => adj p.1 p.2.1 p.2.2)) :
    Poly (fun x => VIGGraphWord.encode (L x) (adj x)) := by
  have ones : Poly (fun _ : C × A => true) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const (α := C × A) (β := Bool) true
  have head : Poly (fun x => (L x).map (fun _ => true)) := Poly.list_map ones ls
  have entry : Poly (fun p : (C × A) × A => adj p.1.1 p.1.2 p.2) :=
    test.comp ((Poly.fst.comp Poly.fst).pair ((Poly.snd.comp Poly.fst).pair Poly.snd))
  have row := Poly.list_map (f := fun (p : C × A) j => adj p.1 p.2 j) entry
    (ls.comp (Poly.fst : Poly (Prod.fst : C × A → C)))
  have matrix := Poly.list_flatMap (f := fun c i => (L c).map (adj c i)) row ls
  have delimiter : Poly (fun _ : C => [false]) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const (α := C) (β := Word) [false]
  have program := Poly.list_append.comp ((Poly.list_append.comp (head.pair delimiter)).pair matrix)
  exact ⟨program.program.congr _ (fun _ => by simp [VIGGraphWord.encode, List.append_assoc])⟩

end RSGPaper.VIGIndexedStrip

end

-- From Work_EIGRawOutput
section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.EIGRawOutput

open OAI.MetricKMedian.Binary.Automatic
open EIGRawGraph EIGNumericRuntime QMCNumericRuntime RSGPaper.VIGNumericVertices
open VIGSATParser (list_all_poly boolEq_poly)
open RSGRecognition (Word)

@[fun_prop] theorem copies_poly : Poly copies := by unfold copies; fun_prop
@[fun_prop] theorem orbitals_poly : Poly orbitals := by unfold orbitals; fun_prop
@[fun_prop] theorem transporter_poly : Poly transporter := by unfold transporter; fun_prop
@[fun_prop] theorem colorFuel_poly : Poly colorFuel := by unfold colorFuel; fun_prop
@[fun_prop] theorem cliqueFuel_poly : Poly cliqueFuel := by unfold cliqueFuel; fun_prop
@[fun_prop] theorem uncolored_poly : Poly uncolored :=
  productList_poly transporter_poly (Poly.list_indices.comp cliqueFuel_poly)
@[fun_prop] theorem bipFuel_poly : Poly bipFuel := by unfold bipFuel; fun_prop
@[fun_prop] theorem output_poly : Poly output :=
  productList_poly uncolored_poly (productList_poly (Poly.list_indices.comp bipFuel_poly)
    (OAI.MetricKMedian.Binary.Automatic.Poly.const choices))

@[fun_prop] theorem band_poly : Poly (fun x : List Bool × ℕ × ℕ => band x.1 x.2.1 x.2.2) := by
  unfold band
  have gen : Poly (fun x : List Bool × ℕ × ℕ => (List.range x.1.length).take (2 * x.2.1 + 1)) :=
    parser_take_poly.comp ((Poly.list_indices.comp Poly.fst).pair (by fun_prop))
  have test : Poly (fun x : (List Bool × ℕ × ℕ) × ℕ => decide (difference x.1.1.length x.1.2.1 x.2 = x.1.2.2)) := by
    fun_prop
  have neg : Poly (fun x : (List Bool × ℕ × ℕ) × ℕ => !decide (difference x.1.1.length x.1.2.1 x.2 = x.1.2.2)) :=
    Poly.bool_not.comp test
  have all := list_all_poly (p := fun x i => !decide (difference x.1.length x.2.1 i = x.2.2)) neg gen
  exact ⟨(Poly.bool_not.comp all).program.congr _ (fun x => by simp [List.any_eq_not_all_not])⟩

section Poly

variable {C : Type} [Coding C]
variable {color : C → Vertex → Vertex → ℕ} {fuel : C → List Bool}

@[fun_prop] theorem uncoloredAdj_poly (hf : Poly fuel)
    (hc : Poly (fun x : C × Vertex × Vertex => color x.1 x.2.1 x.2.2)) :
    Poly (fun x : C × Uncolored × Uncolored => uncoloredAdj (fuel x.1) (color x.1) x.2.1 x.2.2) := by
  unfold uncoloredAdj
  have radius : Poly (fun x : C × Uncolored × Uncolored => color x.1 x.2.1.1 x.2.2.1) :=
    hc.comp (g := fun x : C × Uncolored × Uncolored => (x.1, x.2.1.1, x.2.2.1)) (by fun_prop)
  have digits : Poly (fun x : C × Uncolored × Uncolored => fuel x.1) := hf.comp Poly.fst
  have value : Poly (fun x : C × Uncolored × Uncolored => difference (fuel x.1).length x.2.1.2 x.2.2.2) :=
    difference_poly.comp ((Poly.list_length.comp digits).pair ((by fun_prop : Poly (fun x : C × Uncolored × Uncolored => x.2.1.2)).pair (by fun_prop)))
  have around := band_poly.comp (digits.pair (radius.pair value))
  have nonzero : Poly (fun x : C × Uncolored × Uncolored => decide (color x.1 x.2.1.1 x.2.2.1 ≠ 0)) := by
    have zero := Poly.nat_eq_comp radius (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
    exact ⟨(Poly.bool_not.comp zero).program.congr _ (fun _ => by simp [decide_not])⟩
  have points : Poly (fun x : C × Uncolored × Uncolored => vertexEq x.2.1.1 x.2.2.1) := by fun_prop
  have differ : Poly (fun x : C × Uncolored × Uncolored => decide (x.2.1.2 ≠ x.2.2.2)) := by
    have same : Poly (fun x : C × Uncolored × Uncolored => decide (x.2.1.2 = x.2.2.2)) := by fun_prop
    exact ⟨(Poly.bool_not.comp same).program.congr _ (fun _ => by simp [decide_not])⟩
  have inside := Poly.bool_and.comp (points.pair differ)
  exact Poly.bool_or.comp (inside.pair (Poly.bool_and.comp (nonzero.pair around)))

@[fun_prop] theorem adjacency_poly (hf : Poly fuel)
    (hc : Poly (fun x : C × Vertex × Vertex => color x.1 x.2.1 x.2.2)) :
    Poly (fun x : C × Output × Output => adjacency (fuel x.1) (color x.1) x.2.1 x.2.2) := by
  unfold adjacency
  have graph := (uncoloredAdj_poly hf hc).comp (g := fun x : C × Output × Output => (x.1, x.2.1.1, x.2.2.1)) (by fun_prop)
  have layers : Poly (fun x : C × Output × Output => !(x.2.1.2.2 == x.2.2.2.2)) := by fun_prop
  have samePoint : Poly (fun x : C × Output × Output => uncoloredEq x.2.1.1 x.2.2.1) := by fun_prop
  have sameLabel : Poly (fun x : C × Output × Output => decide (x.2.1.2.1 = x.2.2.2.1)) := by fun_prop
  exact Poly.bool_and.comp (layers.pair (Poly.bool_or.comp (samePoint.pair (Poly.bool_and.comp (sameLabel.pair graph)))))

set_option maxHeartbeats 2500000 in
theorem compile_poly {points : C → List Point} {pin : C → PointPair} {test : C → PointPair → PointPair → Bool}
    (points_poly : Poly points) (pin_poly : Poly pin)
    (test_poly : Poly (fun x : C × PointPair × PointPair => test x.1 x.2.1 x.2.2)) : Poly (compile points pin test) := by
  unfold compile
  let graphColor (c : C) := EIGRawGraph.color (test c) (pin c) (orbitals (points c))
  have colors : Poly (fun x : C × Vertex × Vertex => graphColor x.1 x.2.1 x.2.2) :=
    color_poly pin_poly (orbitals_poly.comp points_poly) test_poly
  let edge (c : C) := adjacency (cliqueFuel (points c)) (graphColor c)
  have edges : Poly (fun x : C × Output × Output => edge x.1 x.2.1 x.2.2) :=
    adjacency_poly (color := graphColor) (fuel := cliqueFuel ∘ points) (cliqueFuel_poly.comp points_poly) colors
  have vertices : Poly (fun c => output (points c)) := output_poly.comp points_poly
  exact VIGIndexedStrip.encode_poly (L := fun c => output (points c)) (adj := edge) vertices edges

end Poly

end RSGPaper.EIGRawOutput

end

open RSGRecognition RSGPaper
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem solution : PolyTime wordEncoding.encode EIGRuntime.reduce := by
  have compile_time : Poly EIGRuntime.compile :=
    EIGRawOutput.compile_poly EIGRawSource.points_poly EIGRawSource.pinPair_poly EIGRawSource.pairTest_poly
  have time : Poly EIGRuntime.reduce :=
    Poly.ite VIGSATParser.canonical_poly (compile_time.comp VIGSATParser.parse_poly)
      (compile_time.comp (OAI.MetricKMedian.Binary.Automatic.Poly.const EIGRuntime.rejectInput))
  exact ⟨(BooleanLists.packProgram.comp (time.program.comp BooleanLists.unpackProgram)).stock⟩
