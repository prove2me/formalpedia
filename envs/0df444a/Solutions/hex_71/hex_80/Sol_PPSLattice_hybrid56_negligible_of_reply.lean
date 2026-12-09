-- Prove2me | solution 1 for PPSLattice.hybrid56_negligible_of_reply
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:03:32.733142+00:00
-- url     : https://prove2.me/submissions/985f739f-7b51-44db-b978-856109a6bc3d

import Definitions.hex_75.hex_0b.Def_PPSLattice_Hybrid56PPTAdapter
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable

set_option autoImplicit false
set_option maxHeartbeats 3000000
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial
open scoped ENNReal BigOperators
namespace PPSLattice.EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩
theorem map {α β : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε)
    (f : α → β) : EventApprox (p.map f) (q.map f) ε := by
  intro S
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' S)
private theorem pmf_event_finite {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S
private theorem positive_mass_le {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε) :
    (∑' x, (p x-q x)) ≤ ε := by
  classical
  let A : Set α := {x | q x < p x}
  have he : q.toOuterMeasure A + (∑' x, (p x-q x)) = p.toOuterMeasure A := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : q x < p x
    · simp [A, hx, add_comm (q x), tsub_add_cancel_of_le hx.le]
    · have hle : p x ≤ q x := le_of_not_gt hx
      simp [A, hx, tsub_eq_zero_of_le hle]
  exact (ENNReal.add_le_add_iff_left (pmf_event_finite q A)).1 (by rw [he]; exact h A)

private theorem bind_input_le {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε)
    (k : α → PMF β) (S : Set β) :
    (p.bind k).toOuterMeasure S ≤ (q.bind k).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, (q x + (p x-q x)) * (k x).toOuterMeasure S := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact le_add_tsub
    _ = (∑' x, q x * (k x).toOuterMeasure S) + (∑' x, (p x-q x) * (k x).toOuterMeasure S) := by
      simp_rw [add_mul, ENNReal.tsum_add]
    _ ≤ _ := by
      refine add_le_add le_rfl ((ENNReal.tsum_le_tsum ?_).trans (positive_mass_le h))
      intro x
      calc
        _ ≤ (p x-q x) * (k x).toOuterMeasure Set.univ := by
          gcongr
          exact Set.subset_univ S
        _ = p x - q x := by
          rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), mul_one]

/-- Applying the same randomized kernel to two laws cannot increase their
additive event error. -/
theorem bind_input {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (k : α → PMF β) :
    EventApprox (p.bind k) (q.bind k) ε :=
  fun S => ⟨bind_input_le (fun T => (h T).1) k S,bind_input_le (fun T => (h T).2) k S⟩

private theorem bind_kernel_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ x S, (f x).toOuterMeasure S ≤ (g x).toOuterMeasure S + ε) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * ((g x).toOuterMeasure S + ε) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact h x S
    _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform error bound on each conditional kernel also bounds the error
after averaging over its initial state. -/
theorem bind_kernel {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ x, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε :=
  fun S => ⟨bind_kernel_le p f g ε (fun x T => (h x T).1) S,
    bind_kernel_le p g f ε (fun x T => (h x T).2) S⟩

end PPSLattice.EventApprox
namespace PPSLattice.EventApprox

theorem symm {α : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε) :
    EventApprox q p ε := fun S => (h S).symm
theorem bind_point {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (test : α → PMF β) (b : β) :
    (p.bind test) b ≤ (q.bind test) b + ε := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using (h.bind_input test {b}).1

end PPSLattice.EventApprox

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace BeyondDS
namespace ExactTupleProgram

private def stageField (w : Str) : Str := w.flatMap (fun b => [true, b])
private def stageTuple (ws : List Str) : Str := ws.flatMap (fun w => stageField w ++ [false, false])

private def stage : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => if a = b then (none, [true, b]) else if b then (none, [false, false]) else (none, [])
  finish _ := []

private def unfinished (cur : Str) : Str → Str
  | a :: b :: rest =>
    if a = b then unfinished (b :: cur) rest else if b then unfinished [] rest else unfinished cur rest
  | _ => cur.reverse

private theorem stage_run (cur w : Str) :
    stageField cur.reverse ++ stage.run none w =
      stageTuple (untupAux cur w) ++ stageField (unfinished cur w) := by
  match w with
  | [] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | [a] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | a :: b :: rest =>
    cases a <;> cases b
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (false :: cur) rest
    · have h := stage_run [] rest
      simp [stage, Transducer.run, untupAux, unfinished, stageTuple, List.append_assoc]
      simpa [stageField, stage, stageTuple] using h
    · simpa [stage, Transducer.run, untupAux, unfinished] using stage_run cur rest
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (true :: cur) rest
termination_by w.length

private def trim : Transducer where
  Q := Option (Option Bool)
  initial := some none
  next s b := match s with
    | none => (none, [b])
    | some none => (some (some b), [])
    | some (some a) => if b then (some none, []) else (none, [a, b])
  finish _ := []

private theorem trim_copy (w : Str) : trim.run none w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

private theorem trim_discard_field (w rest : Str) :
    trim.run (some none) ((stageField w).reverse ++ rest) = trim.run (some none) rest := by
  induction w generalizing rest with
  | nil => rfl
  | cons b w ih =>
    simp only [stageField, List.flatMap_cons, List.reverse_append, List.append_assoc] at ih ⊢
    rw [ih]
    rfl

private theorem trim_stageTuple (ws : List Str) :
    trim.run (some none) (stageTuple ws).reverse = (stageTuple ws).reverse := by
  induction ws using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws w _ =>
    simp only [stageTuple, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, List.append_assoc]
    change trim.run (some none) (false :: false :: _) = _
    change false :: false :: trim.run none _ = _
    rw [trim_copy]
    rfl

private def outputFields : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => (none, if a then [true, b] else [false])
  finish _ := []

private theorem outputFields_stage (w rest : Str) :
    outputFields.run none (stageField w ++ [false, false] ++ rest) = quote w ++ outputFields.run none rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: outputFields.run none (stageField w ++ [false, false] ++ rest) = _
    rw [ih]
    rfl

private theorem outputFields_tuple (ws : List Str) :
    outputFields.run none (stageTuple ws) = encodeList id ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change outputFields.run none ((stageField w ++ [false,false]) ++ stageTuple ws) = _
    rw [outputFields_stage, ih]
    rfl

/-- A concrete finite-stack program implementing the published tuple parser on every raw word. -/
noncomputable def program : PolyProgram id (encodeList id) untup :=
  ((((stage.program.comp PolyProgram.reverse).comp trim.program).comp PolyProgram.reverse).comp
    outputFields.program).of_word (fun w => by
      have hs := stage_run [] w
      simp only [List.reverse_nil, stageField, List.flatMap_nil, List.nil_append] at hs
      change outputFields.run none
        (trim.run (some none) (stage.run none w).reverse).reverse = _
      rw [show stage.run none w = stageTuple (untup w) ++ stageField (unfinished [] w) from hs]
      rw [List.reverse_append, trim_discard_field, trim_stageTuple, List.reverse_reverse,
        outputFields_tuple])

end ExactTupleProgram

/-- The exact tuple parser in the published binary-machine list representation. -/
noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
  ExactTupleProgram.program

end BeyondDS


set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace BeyondDS

private def tupleEncodeTransducer : Transducer where
  Q := Bool
  initial := false
  next pending b := if pending then (false, [b,b]) else if b then (true, []) else (false,[false,true])
  finish _ := []

private theorem run_tupleEncode_quote (w rest : Str) :
    tupleEncodeTransducer.run false (quote w ++ rest) =
      selfDelim w ++ tupleEncodeTransducer.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b,b] ++ tupleEncodeTransducer.run false (quote w ++ rest) = _
    rw [ih]
    rfl

private theorem run_tupleEncode (ws : List Str) :
    tupleEncodeTransducer.run false (encodeList id ws) = tup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change tupleEncodeTransducer.run false (quote w ++ encodeList id ws) = _
    exact (run_tupleEncode_quote w _).trans (congrArg (selfDelim w ++ ·) ih)

/-- The stock binary-machine encoder for the published tuple encoding. -/
noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
  ((BooleanLists.unpackProgram.listMap []).comp tupPolyProgram).congr _ (fun w => by simp)

end BeyondDS
namespace BeyondDS

private theorem untupAux_selfDelim (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons a w ih =>
    change untupAux cur (a :: a :: (selfDelim w ++ rest)) = _
    rw [untupAux, if_pos rfl, ih]
    simp [List.reverse_cons, List.append_assoc]

/-- The exact tuple parser left-inverts serialization on every tuple. -/
theorem tuple_leftInverse : Function.LeftInverse untup tup := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change untupAux [] (selfDelim w ++ tup ws) = _
    rw [untupAux_selfDelim]
    exact congrArg (w :: ·) ih

end BeyondDS
namespace PPSLattice

theorem clog_two_eq_size_pred (q : ℕ) : Nat.clog 2 q = (q - 1).size := by
  by_cases hq : q = 0
  · simp [hq]
  · apply le_antisymm
    · apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      have h := Nat.lt_size_self (q - 1)
      omega
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (show 1 < 2 by decide) q
      omega

theorem poly_binaryDigits : Poly (Nat.bits : ℕ → List Bool) :=
  ⟨PolyProgram.natAsList⟩

theorem poly_wordValue : Poly (Word.value : List Bool → ℕ) :=
  ⟨BooleanLists.valueProgram⟩
theorem encNatLength_poly : Poly (fun xs : Str => encNat xs.length) := by
  have hm : Poly (fun xs : Str => xs.map fun _ => true) :=
    Poly.list_map (Automatic.Poly.const (α:=Str × Bool) true) Poly.identity
  have h := Poly.comp (f := fun p : Str × Str => p.1 ++ p.2) Poly.list_append
    (Poly.pair hm (Automatic.Poly.const ([false] : Str)))
  exact ⟨h.program.congr _ (by
    intro xs
    simp [encNat, List.map_const'])⟩

theorem takeBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).take (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    (show Poly (fun p : Str × ℕ => p.1.take p.2) from ⟨PolyProgram.listTake encodeBool false⟩)
    (Poly.pair hf hg)

theorem dropBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).drop (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2)
    (show Poly (fun p : Str × ℕ => p.1.drop p.2) from ⟨PolyProgram.listDrop encodeBool false⟩)
    (Poly.pair hf hg)

theorem tupleBits_poly : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

theorem untupleBits_poly : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩
private theorem poly_nat_pow {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) (n : ℕ) :
    Poly (fun a => (f a)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Automatic.Poly.const (α:=α) (1:ℕ)
  | succ n ih =>
    simp only [pow_succ]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair ih hf)

theorem poly_eval_polynomial (p : Polynomial ℕ) : Poly p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 + p.2) Poly.nat_add (Poly.pair hp hq)
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul
      (Poly.pair (Automatic.Poly.const (c : ℕ)) (poly_nat_pow Poly.identity n))
theorem decBin_eq_wordValue (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    change Nat.bit a (decBin as) = a.toNat+2*Word.value as
    rw [ih]
    cases a <;> simp [Nat.bit, Nat.add_comm]
private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]
theorem uniformDist_support_length (n : ℕ) {xs : Str} (hx : xs ∈ (AvgPHETH.uniformDist n).support) :
    xs.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp

theorem uniformDist_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype, iidVec, PMF.pure_map]
  rfl

theorem uniformDist_succ (n : ℕ) :
    AvgPHETH.uniformDist (n+1) =
      (PMF.uniformOfFintype Bool).bind fun b => (AvgPHETH.uniformDist n).map (List.cons b) := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype (α:=Bool) (n+1), iidVec, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp, PMF.map_comp, iidVec_uniformOfFintype]
  congr 1
  funext v
  simp [List.ofFn_succ]

/-- Concatenation of independent fair tapes is uniform on the sum of their lengths. -/
theorem uniformDist_append (m n : ℕ) :
    (AvgPHETH.uniformDist m).bind (fun a => (AvgPHETH.uniformDist n).map (a ++ ·)) =
      AvgPHETH.uniformDist (m+n) := by
  induction m with
  | zero =>
    simp only [uniformDist_zero, Nat.zero_add, PMF.pure_bind, List.nil_append]
    exact PMF.map_id _
  | succ m ih =>
    rw [uniformDist_succ, PMF.bind_bind, Nat.succ_add, uniformDist_succ]
    congr 1
    funext c
    rw [PMF.bind_map, ← ih, PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl

/-- Taking a prefix of a longer fair tape gives exactly the shorter fair-tape law. -/
theorem uniformDist_take (m n : ℕ) (hm : m ≤ n) :
    (AvgPHETH.uniformDist n).map (List.take m) = AvgPHETH.uniformDist m := by
  induction m generalizing n with
  | zero =>
    change (AvgPHETH.uniformDist n).map (Function.const Str []) = AvgPHETH.uniformDist 0
    rw [PMF.map_const, uniformDist_zero]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [uniformDist_succ, uniformDist_succ, PMF.map_bind]
      congr 1
      funext b
      rw [PMF.map_comp, ← ih n (by omega), PMF.map_comp]
      rfl
theorem reactiveStep_uniform (D : RestrictedDec.Adversary) (lam r : ℕ)
    (state input : Str) (hr : D.p.eval lam ≤ r) :
    (AvgPHETH.uniformDist r).map (reactiveStep D lam state input) = D.activate lam state input := by
  let cap := D.p.eval lam
  let run : Str → Str × Str := fun tape =>
    let out := BeyondDS.untup (D.f (BeyondDS.tup [encNat lam,state,input,tape]))
    ((out.getD 0 []).take cap,(out.getD 1 []).take cap)
  change (AvgPHETH.uniformDist r).map (run ∘ List.take cap) = _
  rw [← PMF.map_comp, uniformDist_take _ _ hr]
  unfold AvgPHETH.uniformDist RestrictedDec.Adversary.activate
  rw [PMF.map_comp]
  rfl

/-- Compile a reactive step with an explicit unary clock and arbitrary state. -/
theorem reactiveStep_poly (D : RestrictedDec.Adversary) (hD : Poly D.f) :
    Poly (fun a : Str × Str × Str × Str => reactiveStep D a.1.length a.2.1 a.2.2.1 a.2.2.2) := by
  let Budget : (Str × Str × Str × Str) → ℕ := fun a => D.p.eval a.1.length
  have hBudget : Poly Budget := Poly.comp (f := D.p.eval) (poly_eval_polynomial D.p) (by fun_prop)
  have hClock := Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly
    (Poly.fst (α:=Str) (β:=Str×Str×Str))
  have hTape := takeBits_poly (show Poly (fun a : Str × Str × Str × Str => a.2.2.2) by fun_prop) hBudget
  have hArgs : Poly (fun a : Str × Str × Str × Str =>
      [encNat a.1.length,a.2.1,a.2.2.1,a.2.2.2.take (Budget a)]) := by
    exact Poly.comp (f := fun a : Str × Str × Str × Str => [a.1,a.2.1,a.2.2.1,a.2.2.2])
      (by fun_prop) (Poly.pair hClock (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) hTape)))
  have hResult := Poly.comp (f := BeyondDS.untup) untupleBits_poly
    (Poly.comp (f:=D.f) hD (Poly.comp (f := BeyondDS.tup) tupleBits_poly hArgs))
  exact Poly.pair
    (takeBits_poly (Poly.list_getD_comp [] hResult (Automatic.Poly.const 0)) hBudget)
    (takeBits_poly (Poly.list_getD_comp [] hResult (Automatic.Poly.const 1)) hBudget)

end PPSLattice
namespace BeyondDS

private theorem field_length_le_aux (cur w : Str) : ∀ xs ∈ untupAux cur w, xs.length ≤ cur.length+w.length := by
  match w with
  | [] => simp [untupAux]
  | [b] => simp [untupAux]
  | a :: b :: rest =>
    intro xs hx
    rw [untupAux] at hx
    split at hx
    · have h := field_length_le_aux (a::cur) rest xs hx
      simp only [List.length_cons] at h ⊢
      omega
    · split at hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · have h := field_length_le_aux [] rest xs hx
          simp at h
          simp only [List.length_cons]
          omega
      · have h := field_length_le_aux cur rest xs hx
        simp only [List.length_cons]
        omega
termination_by w.length

theorem firstField_length_le (w : Str) : ((untup w).getD 0 []).length ≤ w.length := by
  cases h : untup w with
  | nil => simp [h]
  | cons a as =>
    have hm : a ∈ untupAux [] w := by change a ∈ untup w; simp [h]
    simpa [h] using field_length_le_aux [] w a hm
theorem tup_two_length (a b : Str) : (tup [a,b]).length = 2*a.length+2*b.length+4 := by
  simp [tup, selfDelim]
  omega

end BeyondDS
namespace PPSLattice

theorem encNat_len (n : ℕ) : (encNat n).length = n+1 := by simp [encNat]
theorem nat_size_poly : Poly Nat.size := by
  have h := Poly.comp (f := List.length) Poly.list_length poly_binaryDigits
  exact ⟨h.program.congr _ (by intro n; simp [Function.comp_def,Nat.size_eq_bits_len])⟩
private theorem poly_map_false {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {f : α → List β} (hf : Poly f) : Poly (fun a => List.replicate (f a).length false) := by
  have h : Poly (fun a => (f a).map fun _ => false) :=
    Poly.list_map (Automatic.Poly.const false) hf
  simpa only [List.map_const'] using h

private theorem falseClock_mul (a b : ℕ) :
    (List.replicate a false).flatMap (fun _ => List.replicate b false) = List.replicate (a*b) false := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, List.flatMap_cons, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]

/-- Any fixed polynomial in an input's unary clock can itself be emitted as
a unary clock by a deterministic polynomial-time machine. -/
theorem poly_falseClock_eval (p : ℕ[X]) :
    Poly (fun w : Str => List.replicate (p.eval w.length) false) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he (w : Str) : List.replicate ((p+q).eval w.length) false =
        List.replicate (p.eval w.length) false ++ List.replicate (q.eval w.length) false := by
      rw [Polynomial.eval_add, List.replicate_add]
    exact ⟨(Poly.comp (f:=fun p : Str × Str => p.1++p.2) Poly.list_append
      (Poly.pair hp hq)).program.congr _ (fun w => (he w).symm)⟩
  | monomial d c =>
    have hpow (d : ℕ) : Poly (fun w : Str => List.replicate (w.length^d) false) := by
      induction d with
      | zero => simpa using (Automatic.Poly.const (α:=Str) ([false] : Str))
      | succ d ih =>
        have hclock := poly_map_false (show Poly (fun x : Str × Bool => x.1) from Poly.fst)
        have hn := Poly.list_flatMap (f := fun (w : Str) (_ : Bool) => List.replicate w.length false) hclock ih
        exact ⟨hn.program.congr _ (fun w => by simp [falseClock_mul,pow_succ])⟩
    have hc := Poly.list_flatMap (f := fun (w : Str) (_ : Bool) => List.replicate (w.length^d) false)
      (Poly.comp (f := (fun w : Str => List.replicate (w.length^d) false)) (hpow d) Poly.fst)
      (Automatic.Poly.const (List.replicate c false))
    exact ⟨hc.program.congr _ (fun w => by simp [falseClock_mul])⟩
private theorem sampleCount_clog_poly : Poly (Nat.clog 2) := by
  have h := Poly.comp (f := Nat.size) nat_size_poly (show Poly (fun n : ℕ => n-1) by fun_prop)
  exact ⟨h.program.congr _ (fun n => by simp [clog_two_eq_size_pred])⟩

private def sampleCountInput (x : ℕ × ℕ) : Str := BeyondDS.tup [encNat x.1,encBin x.2]

private def nativeHybrid56Count (nCode qCode : Str → Str) (w : Str) : ℕ :=
  let fields := BeyondDS.untup w
  let lam := ((fields.getD 0 []).length-1)
  let N := Word.value (fields.getD 1 [])
  let n := Word.value (nCode w)
  let q := Word.value (qCode w)
  if 1 ≤ N then Nat.clog 2 N*(n*Nat.clog 2 q)+lam else 0

private theorem nativeHybrid56Count_poly (nCode qCode : Str → Str)
    (hn : Poly nCode) (hq : Poly qCode) : Poly (nativeHybrid56Count nCode qCode) := by
  let F := BeyondDS.untup
  have hg (i : ℕ) : Poly (fun w : Str => (F w).getD i []) :=
    Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)
  have hLam := Poly.comp (f:=fun w : Str => w.length-1) (by fun_prop) (hg 0)
  have hN := Poly.comp (f:=Word.value) poly_wordValue (hg 1)
  have hn' := Poly.comp (f:=Word.value) poly_wordValue hn
  have hq' := Poly.comp (f:=Word.value) poly_wordValue hq
  have hEll := Poly.comp (f:=Nat.clog 2) sampleCount_clog_poly hN
  have hWidth := Poly.comp (f:=Nat.clog 2) sampleCount_clog_poly hq'
  have hValue := Poly.comp (f:=fun p : ℕ × ℕ × ℕ × ℕ => p.1*(p.2.1*p.2.2.1)+p.2.2.2)
    (by fun_prop) (Poly.pair hEll (Poly.pair hn' (Poly.pair hWidth hLam)))
  exact Poly.ite_prop (Poly.nat_le_comp (Automatic.Poly.const 1) hN) hValue (Automatic.Poly.const 0)

private theorem nativeHybrid56Count_exact (P : Params) (nCode qCode : Str → Str)
    (hn : ∀ x : ℕ × ℕ, nCode (sampleCountInput x) = encBin (P.n x.1 x.2))
    (hq : ∀ x : ℕ × ℕ, qCode (sampleCountInput x) = encBin (P.q x.1 x.2))
    (lam N : ℕ) :
    nativeHybrid56Count nCode qCode (sampleCountInput (lam,N)) = hybrid56Samples P lam N := by
  unfold nativeHybrid56Count
  rw [hn (lam,N), hq (lam,N)]
  unfold sampleCountInput
  rw [BeyondDS.tuple_leftInverse]
  simp [encNat_len, encBin, Word.value_bits, hybrid56Samples, Params.m]

theorem hybrid56Samples_polyTime (P : Params) (c : ℕ) (hP : P.Valid c)
    (hConvert : ∀ {f : Str → Str}, PolyTimeComputable f → Poly f) :
    PolyTimeOn (fun x : ℕ × ℕ => BeyondDS.tup [encNat x.1,encBin x.2])
      (fun x => encNat (hybrid56Samples P x.1 x.2)) := by
  obtain ⟨a,ha⟩ := hP.2.1
  obtain ⟨nCode,hN,hn⟩ := hP.2.2.1 P.n (by simp)
  obtain ⟨qCode,hQ,hq⟩ := hP.2.2.1 P.q (by simp)
  have hn' := hConvert hN
  have hq' := hConvert hQ
  let Q : PolyProgram id id qCode :=
    (BooleanLists.packProgram.comp hq'.program).comp BooleanLists.unpackProgram
  let cap := X*((X+C (2:ℕ))^a * Q.sizeBound) + X
  have hBound (lam N : ℕ) : hybrid56Samples P lam N ≤ cap.eval (sampleCountInput (lam,N)).length := by
    let w := sampleCountInput (lam,N)
    let ℓ := Nat.clog 2 N
    have hLen₀ : ℓ ≤ (encBin N).length := by
      rw [Nat.clog_le_iff_le_pow (by decide)]
      simpa [encBin,Nat.size_eq_bits_len] using (Nat.lt_size_self N).le
    have hLen : lam+ℓ ≤ w.length := by
      unfold w sampleCountInput
      rw [BeyondDS.tup_two_length,encNat_len]
      change lam+ℓ ≤ 2*(lam+1)+2*(encBin N).length+4
      omega
    have hLenN : ℓ ≤ w.length := by omega
    have hLenLam : lam ≤ w.length := by omega
    by_cases hN : 1 ≤ N
    · have hnBound := (ha lam N hN).1
      have hP' : P.n lam N ≤ (w.length+2)^a :=
        hnBound.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hLen 2) a)
      have hQ' := Q.length_bound w
      change (qCode w).length ≤ Q.sizeBound.eval w.length at hQ'
      have hqEq : qCode w = encBin (P.q lam N) := hq (lam,N)
      rw [hqEq] at hQ'
      have hqSize : Nat.clog 2 (P.q lam N) ≤ Q.sizeBound.eval w.length := by
        rw [clog_two_eq_size_pred]
        apply (Nat.size_le_size (Nat.sub_le ..)).trans
        simpa [encBin,Nat.size_eq_bits_len] using hQ'
      simp only [hybrid56Samples, if_pos hN, Params.m,cap,Polynomial.eval_add,
        Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_C]
      exact Nat.add_le_add (Nat.mul_le_mul hLenN (Nat.mul_le_mul hP' hqSize)) hLenLam
    · simp [hybrid56Samples,hN]
  let f (w : Str) :=
    encNat ((List.replicate (cap.eval w.length) false).take (nativeHybrid56Count nCode qCode w)).length
  have hf := Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly
    (takeBits_poly (poly_falseClock_eval cap) (nativeHybrid56Count_poly nCode qCode hn' hq'))
  refine ⟨f,⟨((BooleanLists.packProgram.comp hf.program).comp BooleanLists.unpackProgram).stock⟩,?_⟩
  rintro ⟨lam,N⟩
  change f (sampleCountInput (lam,N)) = _
  simp [f,nativeHybrid56Count_exact P nCode qCode hn hq, Nat.min_eq_left (hBound lam N)]
private theorem stage56Choice_poly : Poly stage56Choice := by
  have hv : Poly (fun r : Str × Str => decBin ((BeyondDS.untup r.2).getD 0 [])) :=
    Poly.comp (f := decBin)
      ⟨poly_wordValue.program.congr _ (fun w => (decBin_eq_wordValue w).symm)⟩
      (Poly.list_getD_comp [] (Poly.comp (f := BeyondDS.untup) untupleBits_poly Poly.snd)
        (Automatic.Poly.const 0))
  have h : Poly (fun n : ℕ => max 1 n) := by simp only [max_def]; fun_prop
  exact Poly.comp (f := fun n : ℕ => max 1 n) h hv

private theorem stage56ChoiceWord_poly : Poly stage56ChoiceWord := by
  exact Poly.comp (f := BeyondDS.tup) tupleBits_poly
    (Poly.comp (f := fun s : Str => [s]) (by fun_prop)
      (Poly.comp (f := encBin) poly_binaryDigits stage56Choice_poly))

private theorem stage56State_poly : Poly stage56State :=
  Poly.comp (f := BeyondDS.tup) tupleBits_poly (show Poly (fun r : Str × Str => [r.1,r.2]) by fun_prop)
theorem hybrid56AdapterStep_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (response : Hybrid56Reply) (hReply : Poly response) :
    Poly (hybrid56AdapterStep A response) := by
  let fields := BeyondDS.untup
  have hg (i : ℕ) : Poly (fun w : Str => (fields w).getD i []) :=
    Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)
  have hc := dropBits_poly (hg 0) (Automatic.Poly.const 1)
  have hFirst := Poly.comp (reactiveStep_poly A hA)
    (Poly.pair hc (Poly.pair (Automatic.Poly.const ([] : Str))
      (Poly.pair (Automatic.Poly.const (BeyondDS.tup ([] : List Str))) (hg 3))))
  have hSession := Poly.comp (f := BeyondDS.tup) tupleBits_poly
    (Poly.comp (f := fun r : Str × Str => [r.1,r.2]) (by fun_prop)
      (Poly.pair (Poly.comp (f:=stage56State) stage56State_poly hFirst)
        (Poly.comp (f:=stage56ChoiceWord) stage56ChoiceWord_poly hFirst)))
  have hParse := Poly.comp (f:=BeyondDS.untup) untupleBits_poly (hg 1)
  have hs := Poly.list_getD_comp [] hParse (Automatic.Poly.const 0)
  have hm := Poly.list_getD_comp [] hParse (Automatic.Poly.const 1)
  have hRespond := Poly.comp (f:=response) hReply
    (Poly.pair hc (Poly.pair hs (Poly.pair hm (Poly.pair (hg 2) (hg 3)))))
  have hBit := Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun b : Bool => [[],[b]]) (by fun_prop) hRespond)
  have hEmpty := Poly.comp (f:=List.isEmpty) Poly.list_empty (hg 2)
  have hTest : Poly (fun w : Str => decide (((fields w).getD 2 []).isEmpty = true)) :=
    ⟨hEmpty.program.congr _ (fun w => by cases ((fields w).getD 2 []).isEmpty <;> rfl)⟩
  exact ⟨(Poly.ite_prop hTest hSession hBit).program.congr _ (fun w => by
    simp [hybrid56AdapterStep,fields])⟩
theorem hybrid56Adapter_valid (A : RestrictedDec.Adversary) (hA : Poly A.f) (reply : Hybrid56Reply)
    (hReply : Poly reply) (replyBudget : ℕ[X]) : (hybrid56Adapter A reply replyBudget).Valid := by
  exact ⟨((BooleanLists.packProgram.comp (hybrid56AdapterStep_poly A hA reply hReply).program).comp
    BooleanLists.unpackProgram).stock⟩

private theorem stage56State_len (A : RestrictedDec.Adversary) (lam : ℕ) (tape : Str) :
    (stage56State (reactiveStep A lam [] (BeyondDS.tup []) tape)).length ≤ 4*A.p.eval lam+4 := by
  rw [stage56State,BeyondDS.tup_two_length]
  have h₁ : (reactiveStep A lam [] (BeyondDS.tup []) tape).1.length ≤ A.p.eval lam :=
    List.length_take_le _ _
  have h₂ : (reactiveStep A lam [] (BeyondDS.tup []) tape).2.length ≤ A.p.eval lam :=
    List.length_take_le _ _
  omega

private theorem stage56ChoiceWord_len (A : RestrictedDec.Adversary) (lam : ℕ) (tape : Str) :
    (stage56ChoiceWord (reactiveStep A lam [] (BeyondDS.tup []) tape)).length ≤ 4*A.p.eval lam+4 := by
  let w := (reactiveStep A lam [] (BeyondDS.tup []) tape).2
  let field := (BeyondDS.untup w).getD 0 []
  have hw : w.length ≤ A.p.eval lam := List.length_take_le _ _
  have hField := (BeyondDS.firstField_length_le w).trans hw
  have hBits : (encBin (max 1 (decBin field))).length ≤ A.p.eval lam+1 := by
    have h₀ : (encBin (decBin field)).length ≤ A.p.eval lam := by
      rw [decBin_eq_wordValue]
      exact (Word.bits_value_length field).trans hField
    by_cases hPos : 1 ≤ decBin field
    · simpa only [max_eq_right hPos] using h₀.trans (Nat.le_succ _)
    · simpa only [max_eq_left (by omega : decBin field ≤ 1)] using
        (show (encBin 1).length ≤ A.p.eval lam+1 by simp [encBin])
  have hUnary (b : Str) : (BeyondDS.tup [b]).length = 2*b.length+2 := by
    simp [BeyondDS.tup,BeyondDS.selfDelim,Nat.mul_comm]
  change (BeyondDS.tup [encBin (max 1 (decBin field))]).length ≤ _
  rw [hUnary]
  omega

/-- The adapter's first activation has exactly the original adversary's
first-move law, with its state preserved and its population made positive. -/
theorem hybrid56Adapter_first_law (A : RestrictedDec.Adversary) (reply : Hybrid56Reply)
    (budget : ℕ[X]) (lam : ℕ) :
    (hybrid56Adapter A reply budget).activate lam [] (BeyondDS.tup []) =
      (A.activate lam [] (BeyondDS.tup [])).map (fun r => (stage56State r,stage56ChoiceWord r)) := by
  let B := hybrid56Adapter A reply budget
  let n := B.p.eval lam
  have hn : 4*A.p.eval lam+4 ≤ n := by dsimp [n,B,hybrid56Adapter]; simp; omega
  have hA : A.p.eval lam ≤ n := by omega
  rw [← reactiveStep_uniform A lam n [] (BeyondDS.tup []) hA,PMF.map_comp]
  unfold RestrictedDec.Adversary.activate AvgPHETH.uniformDist
  rw [PMF.map_comp]
  congr 1
  funext bits
  have hlen : ((encNat lam).drop 1).length = lam := by simp [encNat_len]
  let tape := List.ofFn bits
  let res := reactiveStep A lam [] (BeyondDS.tup []) tape
  have hSt : (stage56State res).length ≤ n := (stage56State_len _ _ _).trans hn
  have hMv : (stage56ChoiceWord res).length ≤ n := (stage56ChoiceWord_len _ _ _).trans hn
  have hDecode := BeyondDS.tuple_leftInverse
  dsimp only [Function.comp_def,B,hybrid56Adapter,hybrid56AdapterStep]
  rw [hDecode]
  simp only [List.getD_cons_zero,List.getD_cons_succ]
  simp only [show (BeyondDS.tup []).isEmpty = true from rfl, if_true,hlen]
  rw [hDecode]
  simp only [List.getD_cons_zero,List.getD_cons_succ]
  change ((stage56State res).take n,(stage56ChoiceWord res).take n) = _
  rw [List.take_of_length_le hSt,List.take_of_length_le hMv]

/-- The adapter's second activation sends the decoded first response and
the LWE challenge to the supplied finite continuation. -/
theorem hybrid56Adapter_second_law (A : RestrictedDec.Adversary) (reply : Hybrid56Reply)
    (budget : ℕ[X]) (lam : ℕ) (r : Str × Str) (y : Str) (hy : y.isEmpty = false) :
    (((hybrid56Adapter A reply budget).activate lam (stage56State r) y).map
      (fun p => p.2.headD false)) =
      (AvgPHETH.uniformDist ((hybrid56Adapter A reply budget).p.eval lam)).map
        (fun tape => reply ((encNat lam).drop 1,r.1,r.2,y,tape)) := by
  unfold RestrictedDec.Adversary.activate AvgPHETH.uniformDist
  rw [PMF.map_comp,PMF.map_comp]
  congr 1
  funext w
  have hDecode := BeyondDS.tuple_leftInverse
  have hBudget : 1 ≤ (hybrid56Adapter A reply budget).p.eval lam := by
    simp [hybrid56Adapter]
    omega
  dsimp only [Function.comp_def,hybrid56Adapter,hybrid56AdapterStep]
  rw [hDecode]
  simp only [List.getD_cons_zero,List.getD_cons_succ]
  simp only [hy,Bool.false_eq_true,if_false]
  unfold stage56State
  rw [hDecode,hDecode]
  simp only [List.getD_cons_zero,List.getD_cons_succ]
  rw [List.take_of_length_le (by simpa [hybrid56Adapter] using hBudget)]
  rfl
/-- Pointwise changes to a conditional acceptance probability are averaged by the outer law. -/
theorem bind_true_le_add_average {α : Type} (p : PMF α)
    (f g : α → PMF Bool) (error : α → ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + error a) :
    (p.bind f) true ≤ (p.bind g) true + ∑' a, p a * error a := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← mul_add]
  gcongr
  exact h a

/-- Uniform pointwise probability errors remain bounded by the same error after sampling. -/
theorem bind_true_le_add_uniform {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞) (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤ (p.bind g) true + ε := by
  simpa only [ENNReal.tsum_mul_right, p.tsum_coe, one_mul] using
    bind_true_le_add_average p f g (fun _ => ε) h
private theorem idealReply_exact (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (real : Bool) :
    ( (A.activate lam [] (BeyondDS.tup [])).bind fun r =>
        let N := stage56Choice r
        (lweSample (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N+lam)
          (P.chi lam N) real).bind (hybrid56IdealReply P K sC H F G payload A lam r)) =
      ppsHybrid56LWE P K sC H F G payload A lam real := by
  unfold ppsHybrid56LWE
  apply congrArg (PMF.bind (A.activate lam [] (BeyondDS.tup [])))
  funext r
  dsimp only
  unfold hybrid56IdealReply
  dsimp only
  let fs := BeyondDS.untup r.2
  let N := decBin (fs.getD 0 [])
  let i := decBin (fs.getD 1 [])
  let muA := fs.getD 2 []
  by_cases h : i ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam)
  · have hN : 1 ≤ N := (Finset.mem_Icc.mp h.1).1.trans (Finset.mem_Icc.mp h.1).2
    have hChoice : stage56Choice r = N := max_eq_right hN
    have hr : decBin ((BeyondDS.untup r.2).getD 1 []) ∈
        Finset.Icc 1 (decBin ((BeyondDS.untup r.2).getD 0 [])) ∧
        (payload = true → ((BeyondDS.untup r.2).getD 2 []).length = lam) := h
    simp only [if_pos hr]
    let continuation (selected : ℕ)
        (ab : LWESamplePair (P.q lam selected) (P.n lam selected)
          (Nat.clog 2 selected*P.m lam selected+lam)) (nonce : Str) : PMF Bool :=
      let w := liftHybrid56Challenge P payload lam selected i (lweSplit _ _ _ _ ab)
      hybrid56AfterCRS P K sC H F G payload A lam selected i r.1 nonce w.1
        (ppsLWEProjectionRaw P H payload lam selected i w.1 muA w.2)
    let mixed (selected : ℕ) : PMF Bool :=
      (lweSample (P.q lam selected) (P.n lam selected) (Nat.clog 2 selected*P.m lam selected+lam)
        (P.chi lam selected) real).bind fun ab =>
        (AvgPHETH.uniformDist lam).bind (continuation selected ab)
    calc
      _ = mixed (stage56Choice r) := rfl
      _ = mixed N := congrArg mixed hChoice
      _ = _ := by unfold mixed; rw [PMF.bind_comm]
  · have hr : ¬ (decBin ((BeyondDS.untup r.2).getD 1 []) ∈
        Finset.Icc 1 (decBin ((BeyondDS.untup r.2).getD 0 [])) ∧
        (payload = true → ((BeyondDS.untup r.2).getD 2 []).length = lam)) := h
    simp only [if_neg hr,PMF.bind_const]

theorem stage56Choice_decode (r : Str × Str) :
    decBin ((BeyondDS.untup (stage56ChoiceWord r)).getD 0 []) = stage56Choice r := by
  unfold stage56ChoiceWord
  rw [BeyondDS.tuple_leftInverse]
  simp [decBin_eq_wordValue,encBin,Word.value_bits]

private theorem stage56Choice_pos (r : Str × Str) : 1 ≤ stage56Choice r :=
  le_max_left _ _

private theorem lwe56Wire_nonempty {q n m : ℕ} (z : LWESamplePair q n m) : (lwe56Wire q z).isEmpty = false := by
  have h : 0 < (lwe56Wire q z).length := by unfold lwe56Wire; rw [BeyondDS.tup_two_length]; omega
  cases hZ : lwe56Wire q z with
  | nil => simp [hZ] at h
  | cons b w => rfl

private theorem bind_true_le_add_supported {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞) (h : ∀ a ∈ p.support, f a true ≤ g a true + ε) :
    (p.bind f) true ≤ (p.bind g) true + ε := by
  have hs : ∑' a, p a * ε = ε := by rw [ENNReal.tsum_mul_right,p.tsum_coe,one_mul]
  rw [← hs,PMF.bind_apply,PMF.bind_apply,← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : a ∈ p.support
  · rw [← mul_add]
    gcongr
    exact h a ha
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha]
    simp

/-- The generic adapter gives a concrete LWE distinguisher as soon as its
compiled second-stage responder approximates the specified ideal continuation.
The accuracy loss is the same uniform per-response error. -/
theorem hybrid56Adapter_prob_gap (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (reply : Hybrid56Reply) (budget : ℕ[X])
    (lam : ℕ) (real : Bool) (ε : ℝ≥0∞)
    (hReply : ∀ r ∈ (A.activate lam [] (BeyondDS.tup [])).support,
      ∀ (ab : Hybrid56Input P lam r), EventApprox
      ((AvgPHETH.uniformDist ((hybrid56Adapter A reply budget).p.eval lam)).map
        (fun w => reply ((encNat lam).drop 1,r.1,r.2,lwe56Wire (P.q lam (stage56Choice r)) ab,w)))
      (hybrid56IdealReply P K sC H F G payload A lam r ab) ε) :
    let p := (hybrid56Adapter A reply budget).activate lam [] (BeyondDS.tup [])
    let actual := p.bind fun r0 =>
      let N := decBin ((BeyondDS.untup r0.2).getD 0 [])
      if 1 ≤ N then
        (lweSample (P.q lam N) (P.n lam N) (hybrid56Samples P lam N) (P.chi lam N) real).bind fun ab =>
          ((hybrid56Adapter A reply budget).activate lam r0.1 (lwe56Wire (P.q lam N) ab)).map
            (fun r => r.2.headD false)
      else PMF.pure false
    actual true ≤ (ppsHybrid56LWE P K sC H F G payload A lam real) true+ε ∧
      (ppsHybrid56LWE P K sC H F G payload A lam real) true ≤ actual true+ε := by
  dsimp only
  rw [← idealReply_exact P K sC H F G payload A lam real,hybrid56Adapter_first_law,PMF.bind_map]
  have localBound (r : Str × Str) (hr : r ∈ (A.activate lam [] (BeyondDS.tup [])).support) :
      let N := stage56Choice r
      let l := lweSample (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N+lam) (P.chi lam N) real
      let a := l.bind (fun ab =>
        ((hybrid56Adapter A reply budget).activate lam (stage56State r) (lwe56Wire (P.q lam N) ab)).map
          (fun x => x.2.headD false))
      let b := l.bind (hybrid56IdealReply P K sC H F G payload A lam r)
      a true ≤ b true+ε ∧ b true ≤ a true+ε := by
    dsimp only
    constructor
    · apply bind_true_le_add_uniform
      intro ab
      rw [hybrid56Adapter_second_law _ _ _ _ _ _ (lwe56Wire_nonempty ab)]
      simpa only [PMF.bind_pure] using (hReply r hr ab).bind_point PMF.pure true
    · apply bind_true_le_add_uniform
      intro ab
      rw [hybrid56Adapter_second_law _ _ _ _ _ _ (lwe56Wire_nonempty ab)]
      simpa only [PMF.bind_pure] using (hReply r hr ab).symm.bind_point PMF.pure true
  let responseAt (st : Str) (N m : ℕ) : PMF Bool :=
    (lweSample (P.q lam N) (P.n lam N) m (P.chi lam N) real).bind fun ab =>
      ((hybrid56Adapter A reply budget).activate lam st (lwe56Wire (P.q lam N) ab)).map
        (fun x => x.2.headD false)
  let guarded (st : Str) (N : ℕ) : PMF Bool :=
    if 1 ≤ N then responseAt st N (hybrid56Samples P lam N) else PMF.pure false
  have hg (r : Str × Str) :
      guarded (stage56State r) (decBin ((BeyondDS.untup (stage56ChoiceWord r)).getD 0 [])) =
      responseAt (stage56State r) (stage56Choice r)
        (Nat.clog 2 (stage56Choice r)*P.m lam (stage56Choice r)+lam) := by
    rw [stage56Choice_decode]
    simp only [guarded,if_pos (stage56Choice_pos r),hybrid56Samples]
  constructor
  · apply bind_true_le_add_supported
    intro r hr
    change (guarded (stage56State r) (decBin ((BeyondDS.untup (stage56ChoiceWord r)).getD 0 []))) true ≤ _
    rw [hg]
    exact (localBound r hr).1
  · apply bind_true_le_add_supported
    intro r hr
    change _ ≤ (guarded (stage56State r) (decBin ((BeyondDS.untup (stage56ChoiceWord r)).getD 0 []))) true + ε
    rw [hg]
    exact (localBound r hr).2
private theorem negligible_three {f e g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (he : NoisyOWMPC.Negligible e) (hg : NoisyOWMPC.Negligible g)
    (hb : ∀ n, f n ≤ e n+g n+e n) : NoisyOWMPC.Negligible f := by
  refine ⟨hf,?_⟩
  intro c hc
  obtain ⟨E,hE⟩ := he.2 (c+1) (by linarith)
  obtain ⟨G,hG⟩ := hg.2 (c+1) (by linarith)
  refine ⟨max 3 (max E G),?_⟩
  intro n hn
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hEn : E ≤ n := (le_max_left E G).trans ((le_max_right 3 _).trans hn)
  have hGn : G ≤ n := (le_max_right E G).trans ((le_max_right 3 _).trans hn)
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hnPos : (0:ℝ) < n := by linarith
  have hp : 0 ≤ (n:ℝ)^(-(c+1)) := Real.rpow_nonneg hnPos.le _
  have hpow : (n:ℝ)^(-c) = (n:ℝ)^(-(c+1))*(n:ℝ) := by
    calc
      (n:ℝ)^(-c) = (n:ℝ)^(-(c+1)+1) := by congr 1; ring
      _ = (n:ℝ)^(-(c+1))*(n:ℝ) := by rw [Real.rpow_add hnPos, Real.rpow_one]
  calc
    f n ≤ e n+g n+e n := hb n
    _ ≤ (n:ℝ)^(-(c+1))+(n:ℝ)^(-(c+1))+(n:ℝ)^(-(c+1)) :=
      add_le_add (add_le_add (hE n hEn) (hG n hGn)) (hE n hEn)
    _ ≤ (n:ℝ)^(-c) := by rw [hpow]; nlinarith

/-- Real and uniform LWE indistinguishability transfers to both ideal middle
games from a single uniform PPT challenge responder with negligible error. -/
private theorem checked_hybrid56_negligible
    (hConvert : ∀ {f : Str → Str}, PolyTimeComputable f → Poly f)
    (P : Params) (c : ℕ) (hP : P.Valid c) (hLWE : LWEHardFor P)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (payload : Bool) (A : RestrictedDec.Adversary)
    (hA : A.Valid) (reply : Hybrid56Reply) (hPoly : Poly reply) (budget : ℕ[X])
    (ε : ℕ → ℝ≥0∞) (hFinite : ∀ lam, ε lam ≠ ⊤)
    (hNeg : NoisyOWMPC.Negligible (fun lam => (ε lam).toReal))
    (hReply : ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      ∀ (ab : Hybrid56Input P lam r), EventApprox
      ((AvgPHETH.uniformDist ((hybrid56Adapter A reply budget).p.eval lam)).map
        (fun w => reply ((encNat lam).drop 1,r.1,r.2,lwe56Wire (P.q lam (stage56Choice r)) ab,w)))
      (hybrid56IdealReply P K sC H F G payload A lam r ab) (ε lam)) :
    NoisyOWMPC.Negligible (fun lam =>
      |((ppsHybrid56LWE P K sC H F G payload A lam true) true).toReal -
        ((ppsHybrid56LWE P K sC H F G payload A lam false) true).toReal|) := by
  let D := hybrid56Adapter A reply budget
  obtain ⟨hMachine⟩ := hA
  have hD : D.Valid := hybrid56Adapter_valid A (hConvert ⟨hMachine⟩) reply hPoly budget
  have hHard := hLWE (hybrid56Samples P) (hybrid56Samples_polyTime P c hP hConvert) D hD
  have hGap (lam : ℕ) (real : Bool) :
      |((ppsHybrid56LWE P K sC H F G payload A lam real) true).toReal -
        lweForProb P (hybrid56Samples P) D lam real| ≤ (ε lam).toReal := by
    let actual := ((D.activate lam [] (BeyondDS.tup [])).bind fun r0 =>
      let N := decBin ((BeyondDS.untup r0.2).getD 0 [])
      if 1 ≤ N then
        (lweSample (P.q lam N) (P.n lam N) (hybrid56Samples P lam N) (P.chi lam N) real).bind
          fun ab => (D.activate lam r0.1 (lwe56Wire (P.q lam N) ab)).map (fun r => r.2.headD false)
      else PMF.pure false)
    let ideal := ppsHybrid56LWE P K sC H F G payload A lam real
    have hGapENN : actual true ≤ ideal true+ε lam ∧ ideal true ≤ actual true+ε lam :=
      hybrid56Adapter_prob_gap P K sC H F G payload A reply budget lam real (ε lam) (hReply lam)
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ideal.apply_ne_top _,hFinite lam⟩) hGapENN.1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨actual.apply_ne_top _,hFinite lam⟩) hGapENN.2
    rw [ENNReal.toReal_add (ideal.apply_ne_top _) (hFinite lam)] at h1
    rw [ENNReal.toReal_add (actual.apply_ne_top _) (hFinite lam)] at h2
    change |(ideal true).toReal - (actual true).toReal| ≤ _
    rw [abs_le]
    exact ⟨by linarith,by linarith⟩
  apply negligible_three (fun _ => abs_nonneg _) hNeg hHard
  intro lam
  let a := ((ppsHybrid56LWE P K sC H F G payload A lam true) true).toReal
  let b := ((ppsHybrid56LWE P K sC H F G payload A lam false) true).toReal
  let x := lweForProb P (hybrid56Samples P) D lam true
  let y := lweForProb P (hybrid56Samples P) D lam false
  change |a-b| ≤ (ε lam).toReal + |x-y| + (ε lam).toReal
  calc
    |a-b| ≤ |a-x|+|x-b| := abs_sub_le _ _ _
    _ ≤ |a-x|+(|x-y|+|y-b|) := add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ (ε lam).toReal + (|x-y|+(ε lam).toReal) := by
      have hF : |y-b| ≤ (ε lam).toReal := by rw [abs_sub_comm]; exact hGap lam false
      exact add_le_add (hGap lam true) (add_le_add le_rfl hF)
    _ = _ := by rw [add_assoc]

end PPSLattice

open PPSLattice
theorem solution (P : Params) (c : ℕ) (hP : P.Valid c) (hLWE : LWEHardFor P)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (payload : Bool) (A : RestrictedDec.Adversary)
    (hA : A.Valid) (reply : Hybrid56Reply) (hPoly : Poly reply) (budget : ℕ[X])
    (ε : ℕ → ℝ≥0∞) (hFinite : ∀ lam, ε lam ≠ ⊤)
    (hNeg : NoisyOWMPC.Negligible (fun lam => (ε lam).toReal))
    (hReply : ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      ∀ (ab : Hybrid56Input P lam r), EventApprox
      ((AvgPHETH.uniformDist ((hybrid56Adapter A reply budget).p.eval lam)).map
        (fun w => reply ((encNat lam).drop 1,r.1,r.2,lwe56Wire (P.q lam (stage56Choice r)) ab,w)))
      (hybrid56IdealReply P K sC H F G payload A lam r ab) (ε lam)) :
    NoisyOWMPC.Negligible (fun lam =>
      |((ppsHybrid56LWE P K sC H F G payload A lam true) true).toReal -
        ((ppsHybrid56LWE P K sC H F G payload A lam false) true).toReal|) := by
  exact checked_hybrid56_negligible (fun h => PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable h)
    P c hP hLWE K sC H F G payload A hA reply hPoly budget ε hFinite hNeg hReply

