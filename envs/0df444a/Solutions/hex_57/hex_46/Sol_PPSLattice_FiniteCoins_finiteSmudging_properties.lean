-- Prove2me | solution 1 for PPSLattice.FiniteCoins.finiteSmudging_properties
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:28:58.450283+00:00
-- url     : https://prove2.me/submissions/31287982-fc4d-4bf8-8807-14549bd231c3

import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_57.hex_5e.Def_PPSLattice_FiniteSmudging
import Theorems.hex_5b.hex_94.Thm_PPSLattice_FiniteCoins_pmf_acceptance_coins_modulo_le
import Definitions.hex_4e.hex_1d.Def_PPSLattice_unifInt
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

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

private def unaryScan : Transducer where
  Q := Bool
  initial := true
  next active b := if active && b then (true, [true]) else (false, [])
  finish _ := []

private theorem run_unaryScan_false (w : Str) : unaryScan.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem run_unaryScan (w : Str) : unaryScan.run true w = w.takeWhile id := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact run_unaryScan_false w
    · exact congrArg (true :: ·) ih

noncomputable def decNatPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decNat :=
  (((BooleanLists.unpackProgram.comp unaryScan.program).comp BooleanLists.packProgram).comp
    (PolyProgram.listLength encodeBool false)).congr _ (fun w => by
      change (unaryScan.run true w).length = _
      rw [run_unaryScan]
      rfl)

@[fun_prop] theorem poly_decNat : Poly decNat := ⟨decNatPolyProgram⟩

end BeyondDS

namespace PPSLattice

@[fun_prop] theorem poly_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩

@[fun_prop] theorem poly_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩

@[fun_prop] theorem poly_getD {α : Type} [Coding α] (a : α) :
    Poly (fun x : List α × ℕ => x.1.getD x.2 a) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.list_getD a

@[fun_prop] theorem poly_nat_testBit : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  refine ⟨((PolyProgram.natAsList.product (PolyProgram.identity Nat.bits)).comp
    (PolyProgram.listGetD encodeBool false)).congr _ ?_⟩
  intro x
  change (x.1.bits[x.2]?).getD false = x.1.testBit x.2
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

/-- A clock can be used to request at most a specified number of list indices. -/
def boundedRange (clock : Str) (n : ℕ) : List ℕ := (List.range clock.length).take n

theorem boundedRange_of_le (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    boundedRange clock n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedRange : Poly (fun x : Str × ℕ => boundedRange x.1 x.2) := by
  exact Poly.comp poly_take (Poly.pair (Poly.comp Poly.list_indices Poly.fst) Poly.snd)

end PPSLattice

namespace PPSLattice.FiniteCoins

theorem map_uniform_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have hn : b ≠ e a := by
      intro hb
      apply ha
      exact e.apply_eq_iff_eq_symm_apply.mp hb.symm
    simp [hn]
  · simp

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem map_uniform_prod_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type]
  have sumIt (b : α) :
      (∑ _ : β, if a = b then ((Fintype.card α : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞))⁻¹ else 0) =
        if a = b then (Fintype.card β : ℝ≥0∞) *
            ((Fintype.card α : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞))⁻¹ else 0 := by
    split <;> simp_all [nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun b _ => sumIt b)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hβ0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_comm ((Fintype.card α : ℝ≥0∞)⁻¹),
    ENNReal.mul_inv_cancel_left hβ0 (by simp)]

/-- A prefix of a uniform fair-coin string has the uniform law at its own length. -/
theorem uniformDist_take (k n : ℕ) (h : k ≤ n) :
    (AvgPHETH.uniformDist n).map (fun w => w.take k) = AvgPHETH.uniformDist k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  let e : (Fin (k+r) → Bool) ≃ (Fin k → Bool) × (Fin r → Bool) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have fn : (fun v : Fin (k+r) → Bool => (List.ofFn v).take k) =
      (List.ofFn ∘ Prod.fst) ∘ e := by
    funext v
    rw [← Fin.ofFn_take_eq_take_ofFn (Nat.le_add_right k r)]
    rfl
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  change (PMF.uniformOfFintype (Fin (k+r) → Bool)).map (fun v => (List.ofFn v).take k) = _
  rw [fn, ← PMF.map_comp, map_uniform_equiv, ← PMF.map_comp, map_uniform_prod_fst]


end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins

private theorem uniform_prod_eq_bind {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    PMF.uniformOfFintype (α × β) = (PMF.uniformOfFintype α).bind
      (fun a => (PMF.uniformOfFintype β).map (fun b => (a,b))) := by
  classical
  ext x
  rcases x with ⟨a,b⟩
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    Fintype.card_prod, Nat.cast_mul, Prod.mk.injEq]
  have hInner (a' : α) : (∑ j : β,
      if a = a' ∧ b = j then (Fintype.card β : ℝ≥0∞)⁻¹ else 0) =
        if a = a' then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h : a = a'
    · simp [h]
    · simp [h]
  simp only [hInner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))

/-- Drawing two independent fair-bit words and concatenating them gives exactly the raw uniform
law at the combined length. This keeps the public-key ciphertext representation uniform. -/
theorem uniformDist_bind_append (n k : ℕ) :
    (AvgPHETH.uniformDist n).bind (fun l => (AvgPHETH.uniformDist k).map (fun r => l ++ r)) =
      AvgPHETH.uniformDist (n + k) := by
  let e : (Fin (n+k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let col (p : (Fin n → Bool) × (Fin k → Bool)) := List.ofFn p.1 ++ List.ofFn p.2
  have h : (col ∘ e) = (List.ofFn : (Fin (n+k) → Bool) → List Bool) := by
    funext f
    change (List.ofFn fun i => f (i.castAdd k)) ++ (List.ofFn fun j => f (j.natAdd n)) = List.ofFn f
    exact List.ofFn_add.symm
  unfold AvgPHETH.uniformDist
  rw [PMF.bind_map]
  simp only [PMF.map_comp]
  rw [← h, ← PMF.map_comp, map_uniform_equiv, uniform_prod_eq_bind, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, col]

end PPSLattice.FiniteCoins

namespace PPSLattice

theorem uniformDist_support_length (n : ℕ) {xs : Str} (hx : xs ∈ (AvgPHETH.uniformDist n).support) :
    xs.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp

private theorem uniformDist_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  unfold AvgPHETH.uniformDist
  rw [show (List.ofFn : (Fin 0 → Bool) → Str) = Function.const _ [] from funext (fun _ => rfl),
    PMF.map_const]

private theorem pmf_bind_congr_support {α β : Type}
    (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul, zero_mul]

/-- Split a tape into fixed-size blocks and run one deterministic sampler on
each block, in increasing block order. -/
def sampleFairChunks {α : Type} (g : Str → α) (k : ℕ) : (m : ℕ) → Str → (Fin m → α)
  | 0, _ => Fin.elim0
  | m+1, bits => Fin.cons (g (bits.take k)) (sampleFairChunks g k m (bits.drop k))

/-- A single tape of k*m fair bits provides exactly m independent k-bit
inputs to the deterministic sampler. -/
theorem sampleFairChunks_law {α : Type} (g : Str → α) (k m : ℕ) :
    (AvgPHETH.uniformDist (k*m)).map (sampleFairChunks g k m) =
      iidVec ((AvgPHETH.uniformDist k).map g) m := by
  induction m with
  | zero => simp [sampleFairChunks,iidVec,uniformDist_zero,PMF.pure_map]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*m) k, ← FiniteCoins.uniformDist_bind_append, PMF.map_bind, iidVec, PMF.bind_map]
    apply pmf_bind_congr_support
    intro a ha
    have hlen := uniformDist_support_length k ha
    rw [PMF.map_comp, ← ih]
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext b
    change Fin.cons (α:=fun _ : Fin (m+1) => α) (g ((a++b).take k))
      (sampleFairChunks g k m ((a++b).drop k)) =
      Fin.cons (α:=fun _ : Fin (m+1) => α) (g a) (sampleFairChunks g k m b)
    rw [List.take_left' hlen, List.drop_left' hlen]

end PPSLattice

namespace PPSLattice.FiniteCoins

private theorem poly_nat_power (k : ℕ) : Poly (fun n : ℕ => n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (OAI.MetricKMedian.Binary.Automatic.Poly.const (1 : ℕ) : Poly (fun _ : ℕ => 1))
  | succ k ih =>
    simp only [pow_succ]
    exact Poly.comp Poly.nat_mul (Poly.pair ih Poly.identity)

@[fun_prop] theorem poly_eval_nat (p : Polynomial ℕ) : Poly (fun n : ℕ => p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp Poly.nat_add (Poly.pair hp hq)
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have pa : Poly (fun _ : ℕ => a) := OAI.MetricKMedian.Binary.Automatic.Poly.const a
    have h : Poly ((fun z : ℕ × ℕ => z.1 * z.2) ∘ (fun b : ℕ => (a, b ^ n))) :=
      Poly.comp (f := fun z : ℕ × ℕ => z.1 * z.2) (g := fun b : ℕ => (a, b ^ n))
        Poly.nat_mul (Poly.pair pa (poly_nat_power n))
    exact h

end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins

theorem stock_of_listPoly {f : Str → Str} (h : Poly f) : PolyTimeComputable f :=
  ⟨((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).stock⟩

@[fun_prop] theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

@[fun_prop] theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] theorem poly_cons_apply {α β : Type} [Coding α] [Coding β]
    {f : α → β} {as : α → List β} (hf : Poly f) (has : Poly as) : Poly (fun w => f w :: as w) :=
  Poly.comp Poly.list_cons (Poly.pair hf has)

@[fun_prop] theorem poly_getD_apply {α β : Type} [Coding α] [Coding β] {d : β}
    {f : α → List β} {n : α → ℕ} (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).getD (n w) d) :=
  Poly.comp (poly_getD d) (Poly.pair hf hn)

@[fun_prop] theorem poly_take_apply {α : Type} [Coding α] {f : α → Str} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).take (n w)) :=
  Poly.comp poly_take (Poly.pair hf hn)

@[fun_prop] theorem poly_drop_apply {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {f : α → List β} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).drop (n w)) :=
  Poly.comp poly_drop (Poly.pair hf hn)

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def vectorCode (x : Str) (count : ℕ) : Str := BeyondDS.tup [x, encNat count]

private def vectorExec (M : Str → Str) (p : Polynomial ℕ) (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let header := BeyondDS.untup (fields.getD 0 [])
  let coin := fields.getD 1 []
  let x := header.getD 0 []
  let count := header.getD 1 []
  let k := p.eval x.length
  let indices := boundedRange count (BeyondDS.decNat count)
  BeyondDS.tup (indices.map fun j => M (BeyondDS.tup [x,(coin.drop (k*j)).take k]))

private theorem vectorExec_poly (M : Str → Str) (p : Polynomial ℕ) (hM : PolyTimeComputable M) :
    PolyTimeComputable (vectorExec M p) := by
  have hMp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  apply stock_of_listPoly
  unfold vectorExec
  dsimp only
  fun_prop

private theorem vectorExec_eq (M : Str → Str) (p : Polynomial ℕ) (x : Str) (count : ℕ) (coin : Str) :
    vectorExec M p (BeyondDS.tup [vectorCode x count, coin]) =
      BeyondDS.tup ((List.range count).map
        (fun j => M (BeyondDS.tup [x,(coin.drop (p.eval x.length * j)).take (p.eval x.length)]))) := by
  have hLen : (encNat count).length = count + 1 := by
    simp [encNat]
  simp [vectorExec, vectorCode, boundedRange_of_le _ _ (by omega : count ≤ (encNat count).length)]

private theorem sampleFairChunks_apply {α : Type} (g : Str → α) (width count : ℕ) (coin : Str)
    (j : Fin count) :
    sampleFairChunks g width count coin j = g ((coin.drop (width*j.val)).take width) := by
  induction count generalizing coin with
  | zero => exact Fin.elim0 j
  | succ count ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [sampleFairChunks]
    · simp [sampleFairChunks,ih, Nat.mul_succ, Nat.add_comm]

private theorem sampleFairChunks_take {α : Type} (g : Str → α) (width count : ℕ) (coin : Str) :
    sampleFairChunks g width count (coin.take (width*count)) = sampleFairChunks g width count coin := by
  funext j
  rw [sampleFairChunks_apply, sampleFairChunks_apply, List.drop_take, List.take_take]
  have h : width ≤ width*count - width*j.val := by
    have hm := Nat.mul_le_mul_left width j.isLt
    rw [Nat.mul_succ] at hm
    omega
  rw [Nat.min_eq_left h]

private theorem vectorExec_chunks (M : Str → Str) (p : Polynomial ℕ) (x : Str) (count : ℕ) (coin : Str) :
    vectorExec M p (BeyondDS.tup [vectorCode x count, coin]) =
      BeyondDS.tup (List.ofFn (sampleFairChunks (fun z => M (BeyondDS.tup [x,z])) (p.eval x.length) count coin)) := by
  rw [vectorExec_eq]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [sampleFairChunks_apply]

private theorem length_selfDelim_vector (w : Str) : (BeyondDS.selfDelim w).length = 2 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (b :: b :: BeyondDS.selfDelim w).length = _
    simp only [List.length_cons, ih]
    omega

private theorem vectorCode_lengths (x : Str) (n : ℕ) :
    x.length ≤ (vectorCode x n).length ∧ n ≤ (vectorCode x n).length := by
  simp [vectorCode, BeyondDS.tup, length_selfDelim_vector, encNat]
  omega

theorem eval_mono_nat (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y h
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial e a =>
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left a (Nat.pow_le_pow_left h e)

/-- A variable number of independent repetitions of the same sampler can use one polynomial
coin tape, when the repetition count is in unary. Samples are returned in order in a tuple. -/
theorem pptSampler_iid_tuple {ι : Type} (code : ι → Str) (law : ι → PMF Str)
    (h : PPTSampler code law) :
    PPTSampler (fun a : ι × ℕ => BeyondDS.tup [code a.1, encNat a.2])
      (fun a => (iidVec (law a.1) a.2).map (fun samples => BeyondDS.tup (List.ofFn samples))) := by
  obtain ⟨M,p,hM,hLaw⟩ := h
  refine ⟨vectorExec M p,p*Polynomial.X,vectorExec_poly M p hM,?_⟩
  rintro ⟨a,n⟩
  let x := code a
  let k := p.eval x.length
  let input := vectorCode x n
  let B := (p*Polynomial.X).eval input.length
  let step := fun coin => M (BeyondDS.tup [x,coin])
  let encode := fun (samples : Fin n → Str) => BeyondDS.tup (List.ofFn samples)
  let acc := fun coin => encode (sampleFairChunks step k n coin)
  have hBudget : k*n ≤ B := by
    dsimp only [B]
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    obtain ⟨h₁,h₂⟩ := vectorCode_lengths x n
    exact Nat.mul_le_mul (eval_mono_nat p h₁) h₂
  have hScalar : law a = (AvgPHETH.uniformDist k).map step := by
    rw [hLaw a, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  have hMachine : (AvgPHETH.uniformDist B).map acc =
      (PMF.uniformOfFintype (Fin B → Bool)).map
        (fun b => vectorExec M p (BeyondDS.tup [input,List.ofFn b])) := by
    rw [AvgPHETH.uniformDist,PMF.map_comp]
    apply congrArg (fun f => (PMF.uniformOfFintype (Fin B → Bool)).map f)
    funext b
    exact (vectorExec_chunks M p x n (List.ofFn b)).symm
  change (iidVec (law a) n).map encode = _
  refine Eq.trans ?_ hMachine
  rw [hScalar, ← sampleFairChunks_law, PMF.map_comp]
  change (AvgPHETH.uniformDist (k*n)).map acc = _
  rw [← PPSLattice.FiniteCoins.uniformDist_take _ _ hBudget, PMF.map_comp]
  apply congrArg (fun g => (AvgPHETH.uniformDist B).map g)
  funext b
  exact congrArg encode (sampleFairChunks_take step k n b)

end PPSLattice.FiniteCoins

namespace PPSLattice

private theorem decBin_eq_value (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit b (decBin w) = b.toNat + 2 * Word.value w
    rw [ih, Nat.bit_val, Nat.add_comm]

noncomputable def decBinPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decBin :=
  BooleanLists.valueProgram.congr _ (fun w => (decBin_eq_value w).symm)

@[fun_prop] theorem poly_decBin : Poly decBin := ⟨decBinPolyProgram⟩

theorem clog_two_eq_size_pred (q : ℕ) : Nat.clog 2 q = (q-1).size := by
  by_cases hq : q = 0
  · simp [hq]
  · apply Nat.le_antisymm
    · apply Nat.clog_le_of_le_pow
      have h := Nat.lt_size_self (q-1)
      omega
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (by decide : 1 < 2) q
      omega

@[fun_prop] theorem poly_clog_two : Poly (Nat.clog 2) := by
  refine ⟨(((PolyProgram.identity Nat.bits).fanout (PolyProgram.constant Nat.bits Nat.bits 1)).comp
    PolyProgram.natSub |>.comp PolyProgram.natSize).congr _ ?_⟩
  intro q
  exact (clog_two_eq_size_pred q).symm

end PPSLattice



namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS



namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]


end PPSLattice

namespace PPSLattice

private theorem decBin_lt_pow_length (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length+1)
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

theorem clog_decBin_le_length (w : Str) : Nat.clog 2 (decBin w) ≤ w.length :=
  Nat.clog_le_of_le_pow (decBin_lt_pow_length w).le


end PPSLattice

namespace PPSLattice

@[fun_prop] theorem poly_nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem poly_nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

/-- Use the first `n` positions of a clock to write at most `n` copies of a bit. -/
def boundedReplicate (clock : Str) (n : ℕ) (b : Bool) : Str := (clock.take n).map fun _ => b

theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedReplicate :
    Poly (fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2) := by
  unfold boundedReplicate
  refine Poly.list_map (f := fun (x : Str × ℕ × Bool) (_ : Bool) => x.2.2)
    (as := fun (x : Str × ℕ × Bool) => x.1.take x.2.1) ?_ ?_
  · exact Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  · exact Poly.comp poly_take (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))

/-- Construct a clock with squared length, without any large binary-to-unary expansion. -/
def squareClock (w : Str) : Str := w.flatMap fun _ => w

@[simp] theorem length_squareClock (w : Str) : (squareClock w).length = w.length * w.length := by
  have he (xs : Str) : (xs.flatMap fun _ => w).length = xs.length*w.length := by
    induction xs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  exact he w

@[fun_prop] theorem poly_squareClock : Poly squareClock := by
  unfold squareClock
  fun_prop

def cubeClock (w : Str) : Str := w.flatMap fun _ => squareClock w

@[simp] theorem length_cubeClock (w : Str) : (cubeClock w).length = w.length^3 := by
  have he (xs : Str) : (xs.flatMap fun _ => squareClock w).length = xs.length*(squareClock w).length := by
    induction xs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  unfold cubeClock
  rw [he, length_squareClock]
  ring

@[fun_prop] theorem poly_cubeClock : Poly cubeClock := by
  unfold cubeClock
  fun_prop

/-- Write the first test bits of a number, using a clock as the output length bound. -/
def boundedFixedBits (clock : Str) (n x : ℕ) : Str :=
  (boundedRange clock n).map x.testBit

theorem boundedFixedBits_of_le (clock : Str) (n x : ℕ) (h : n ≤ clock.length) :
    boundedFixedBits clock n x = AvoidPlast.fixedBits n x := by
  simp only [boundedFixedBits, boundedRange_of_le _ _ h, AvoidPlast.fixedBits]

@[fun_prop] theorem poly_boundedFixedBits :
    Poly (fun x : Str × ℕ × ℕ => boundedFixedBits x.1 x.2.1 x.2.2) := by
  unfold boundedFixedBits
  fun_prop


end PPSLattice

namespace PPSLattice.FiniteCoins

theorem decBin_lt_pow (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have h : decBin (b :: w) = 2 * decBin w + b.toNat := by cases b <;> rfl
    cases b <;> simp only [h, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ'] <;> omega

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- Encode the extra statistical-precision parameter in unary and the range size in binary. -/
def sampleCode (a : ℕ × ℕ) : Str := BeyondDS.tup [encNat a.1, encBin a.2]

/-- The finite-coin law whose output is the binary code of the reduction modulo the range size. -/
noncomputable def sampleLaw (a : ℕ × ℕ) : PMF Str :=
  (AvgPHETH.uniformDist (Nat.clog 2 a.2 + a.1)).map (fun w => encBin (decBin w % a.2))

private def sampleMachine (w : Str) : Str :=
  let words := BeyondDS.untup w
  let fields := BeyondDS.untup (words.getD 0 [])
  let lam := BeyondDS.decNat (fields.getD 0 [])
  let m := decBin (fields.getD 1 [])
  let bits := (words.getD 1 []).take (Nat.clog 2 m + lam)
  encBin (decBin bits % m)

@[fun_prop] private theorem poly_encBin : Poly encBin := ⟨PolyProgram.natAsList⟩

private theorem sampleMachine_polytime : PolyTimeComputable sampleMachine := by
  have hp : Poly sampleMachine := by
    unfold sampleMachine
    dsimp only
    fun_prop
  exact ⟨((BooleanLists.packProgram.comp hp.program).comp BooleanLists.unpackProgram).stock⟩

private theorem code_length_clock (a : ℕ × ℕ) : Nat.clog 2 a.2 + a.1 ≤ (sampleCode a).length := by
  have hn : Nat.clog 2 a.2 ≤ (encBin a.2).length := by
    have hLower := FiniteCoins.decBin_lt_pow (encBin a.2)
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa using hLower.le)
  simp only [sampleCode, BeyondDS.tup_length_eq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, encNat, List.length_append, List.length_replicate]
  omega

/-- The dyadic modulo law is the exact law of a bounded polynomial-time parser and arithmetic
machine with a single linear global coin budget. -/
theorem pptSampler_modulo : PPTSampler sampleCode sampleLaw := by
  refine ⟨sampleMachine, Polynomial.X, sampleMachine_polytime, ?_⟩
  intro a
  let k := Nat.clog 2 a.2 + a.1
  let n := (sampleCode a).length
  have hk : k ≤ n := code_length_clock a
  have hPoint (c : Fin n → Bool) : sampleMachine (BeyondDS.tup [sampleCode a, List.ofFn c]) =
      encBin (decBin ((List.ofFn c).take k) % a.2) := by
    simp [sampleMachine, sampleCode, k]
  have hClock : (Polynomial.X : Polynomial ℕ).eval (sampleCode a).length = n := Polynomial.eval_X
  let experiment (width : ℕ) : PMF Str := (PMF.uniformOfFintype (Fin width → Bool)).map
    (fun c => sampleMachine (BeyondDS.tup [sampleCode a, List.ofFn c]))
  change sampleLaw a = experiment ((Polynomial.X : Polynomial ℕ).eval (sampleCode a).length)
  rw [hClock]
  change sampleLaw a = (PMF.uniformOfFintype (Fin n → Bool)).map _
  rw [show (fun c : Fin n → Bool => sampleMachine (BeyondDS.tup [sampleCode a, List.ofFn c])) =
      (fun c => encBin (decBin ((List.ofFn c).take k) % a.2)) from funext hPoint]
  change sampleLaw a = (PMF.uniformOfFintype (Fin n → Bool)).map
    ((fun w => encBin (decBin w % a.2)) ∘ (fun w : Str => w.take k) ∘ List.ofFn)
  rw [← PMF.map_comp, ← PMF.map_comp]
  change sampleLaw a = ((AvgPHETH.uniformDist n).map (fun w => w.take k)).map _
  rw [uniformDist_take k n hk]
  rfl


end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def recodedMachine (pre M : Str → Str) (p : Polynomial ℕ) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let y := pre (fs.getD 0 [])
  let coins := (fs.getD 1 []).take (p.eval y.length)
  M (BeyondDS.tup [y,coins])

private theorem recodedMachine_poly (pre M : Str → Str) (p : Polynomial ℕ)
    (hPre : PolyTimeComputable pre) (hM : PolyTimeComputable M) :
    PolyTimeComputable (recodedMachine pre M p) := by
  have hPre' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hPre
  have hM' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  apply stock_of_listPoly
  unfold recodedMachine
  dsimp only
  fun_prop

/-- A PPT sampler can run after deterministic polynomial-time input preprocessing. Its global
coin polynomial is padded for the maximum intermediate code length. -/
theorem pptSampler_recode {ι : Type} (code data : ι → Str) (law : ι → PMF Str)
    (hPre : PolyTimeOn code data) (hLaw : PPTSampler data law) : PPTSampler code law := by
  obtain ⟨pre,hPre,eqPre⟩ := hPre
  obtain ⟨M,p,hM,eqM⟩ := hLaw
  let base (a : ι) := (code a).length + 2
  have hPreOn : PolyTimeOn code data := ⟨pre,hPre,eqPre⟩
  obtain ⟨c,hc⟩ := hPreOn.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun a => by dsimp [base]; omega) (fun a => by simp [base])
  let B := p.comp ((Polynomial.X+2)^c)
  refine ⟨recodedMachine pre M p,B,recodedMachine_poly pre M p hPre hM,?_⟩
  intro a
  let x := code a
  let y := data a
  let n := p.eval y.length
  let budget := B.eval x.length
  let exec := fun coin => M (BeyondDS.tup [y,coin])
  have hBudget : n ≤ budget := by
    dsimp only [budget,B]
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    exact eval_mono_nat p (hc a)
  have exe : (AvgPHETH.uniformDist n).map exec = law a := by
    rw [eqM a, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  have hp : (AvgPHETH.uniformDist budget).map (exec ∘ fun coin => coin.take n) =
      (PMF.uniformOfFintype (Fin budget → Bool)).map
        (fun b => recodedMachine pre M p (BeyondDS.tup [x,List.ofFn b])) := by
    rw [AvgPHETH.uniformDist, PMF.map_comp]
    apply congrArg (fun f => (PMF.uniformOfFintype (Fin budget → Bool)).map f)
    funext b
    simp [exec, recodedMachine, x, y, n, eqPre]
  refine Eq.trans ?_ hp
  rw [← PMF.map_comp, uniformDist_take _ _ hBudget, exe]

private def mapMachine (g : Str × Str → Str) (M : Str → Str) (w : Str) : Str :=
  g ((BeyondDS.untup w).getD 0 [], M w)

private theorem mapMachine_poly (g : Str × Str → Str) (M : Str → Str) (hG : Poly g)
    (hM : PolyTimeComputable M) : PolyTimeComputable (mapMachine g M) := by
  have hMp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  apply stock_of_listPoly
  unfold mapMachine
  fun_prop

/-- A deterministic polynomial-time postprocessing step may use both the input code and the
sample produced. It uses the original sampler's exact global coin budget. -/
theorem pptSampler_map_code {ι : Type} {code : ι → Str} {law : ι → PMF Str} (g : Str × Str → Str)
    (hG : Poly g) (h : PPTSampler code law) :
    PPTSampler code (fun a => (law a).map fun r => g (code a,r)) := by
  obtain ⟨M,p,hM,eqM⟩ := h
  refine ⟨mapMachine g M,p,mapMachine_poly g M hG hM,?_⟩
  intro a
  change (law a).map (fun r => g (code a,r)) = _
  rw [eqM a, PMF.map_comp]
  apply congrArg (fun f => (PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map f)
  funext c
  simp [mapMachine, Function.comp_def]

end PPSLattice.FiniteCoins

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private abbrev Search := ℕ × ℕ × ℕ

private def sqrtStep (p : Search × Bool) : Search :=
  let s := p.1
  let mid := (s.2.1+s.2.2)/2
  if mid*mid ≤ s.1 then (s.1,mid,s.2.2) else (s.1,s.2.1,mid)

private theorem sqrtStep_poly : Poly sqrtStep := by
  unfold sqrtStep
  dsimp only
  fun_prop

private theorem sqrtStep_bounded (s : Search) (b : Bool) (M : ℕ)
    (h₁ : s.2.1 ≤ M) (h₂ : s.2.2 ≤ M) :
    (sqrtStep (s,b)).1 = s.1 ∧ (sqrtStep (s,b)).2.1 ≤ M ∧ (sqrtStep (s,b)).2.2 ≤ M := by
  unfold sqrtStep
  dsimp only
  split <;> simp <;> omega

private theorem sqrtFold_bounded (bits : List Bool) (s : Search) (M : ℕ)
    (h₁ : s.2.1 ≤ M) (h₂ : s.2.2 ≤ M) :
    let r := bits.foldl (fun x b => sqrtStep (x,b)) s
    r.1 = s.1 ∧ r.2.1 ≤ M ∧ r.2.2 ≤ M := by
  induction bits generalizing s with
  | nil => exact ⟨rfl,h₁,h₂⟩
  | cons b bs ih =>
    obtain ⟨hs,hlo,hhi⟩ := sqrtStep_bounded s b M h₁ h₂
    obtain ⟨ht,hlo',hhi'⟩ := ih _ hlo hhi
    exact ⟨ht.trans hs,hlo',hhi'⟩

private theorem sqrtLoop_bound (as : List Bool) (s : Search) (pre suf : List Bool) (_ : as = pre++suf) :
    (enc (pre.foldl (fun x b => sqrtStep (x,b)) s)).length ≤
      ((4 : Polynomial ℕ)*Polynomial.X + 4).eval (enc (as,s)).length := by
  let M := max s.2.1 s.2.2
  obtain ⟨hs,hlo,hhi⟩ := sqrtFold_bounded pre s M (le_max_left ..) (le_max_right ..)
  have hM : M.size ≤ s.2.1.size + s.2.2.size := by
    dsimp [M]
    rw [max_def]
    split <;> omega
  let r := pre.foldl (fun x b => sqrtStep (x,b)) s
  have l : r.2.1.size ≤ M.size := Nat.size_le_size hlo
  have h : r.2.2.size ≤ M.size := Nat.size_le_size hhi
  have hs' : r.1.size = s.1.size := congrArg Nat.size hs
  change (encodePair Nat.bits (encodePair Nat.bits Nat.bits) r).length ≤
    ((4 : Polynomial ℕ)*Polynomial.X + 4).eval
      (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodePair Nat.bits Nat.bits)) (as,s)).length
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,encodePair_length]
  have hn : 2*r.1.size+1+(2*r.2.1.size+1+r.2.2.size) ≤
      4*(2*(encodeList encodeBool as).length+1+(2*s.1.size+1+(2*s.2.1.size+1+s.2.2.size)))+4 := by
    rw [hs']
    omega
  simpa only [Nat.size_eq_bits_len] using hn

private theorem sqrtLoop_poly : Poly (fun x : List Bool × Search =>
    x.1.foldl (fun s b => sqrtStep (s,b)) x.2) :=
  ⟨sqrtStep_poly.program.listFold false ((4 : Polynomial ℕ)*Polynomial.X + 4) sqrtLoop_bound⟩

private theorem sqrtStep_inv (s : Search) (b : Bool) (k : ℕ)
    (hLo : s.2.1 ≤ s.1.sqrt) (hHi : s.1.sqrt < s.2.2)
    (hGap : s.2.2-s.2.1 ≤ 2^(k+1)) :
    let t := sqrtStep (s,b)
    t.1 = s.1 ∧ t.2.1 ≤ t.1.sqrt ∧ t.1.sqrt < t.2.2 ∧ t.2.2-t.2.1 ≤ 2^k := by
  unfold sqrtStep
  dsimp only
  rw [pow_succ] at hGap
  split
  · rename_i hmid
    refine ⟨rfl,Nat.le_sqrt.mpr hmid,hHi,?_⟩
    change s.2.2-(s.2.1+s.2.2)/2 ≤ 2^k
    omega
  · rename_i hmid
    have hmid' : s.1 < ((s.2.1+s.2.2)/2)*((s.2.1+s.2.2)/2) := Nat.lt_of_not_ge hmid
    refine ⟨rfl,hLo,Nat.sqrt_lt.mpr hmid',?_⟩
    change (s.2.1+s.2.2)/2-s.2.1 ≤ 2^k
    omega

private theorem sqrtLoop_correct (bits : List Bool) (s : Search)
    (hLo : s.2.1 ≤ s.1.sqrt) (hHi : s.1.sqrt < s.2.2)
    (hGap : s.2.2-s.2.1 ≤ 2^bits.length) :
    (bits.foldl (fun x b => sqrtStep (x,b)) s).2.1 = s.1.sqrt := by
  induction bits generalizing s with
  | nil =>
    simp only [List.length_nil,pow_zero] at hGap
    change s.2.1 = s.1.sqrt
    omega
  | cons b bs ih =>
    have ⟨hs, hlo, hhi, hg⟩ := sqrtStep_inv s b bs.length hLo hHi hGap
    simpa only [List.foldl_cons,hs] using ih (sqrtStep (s,b)) hlo hhi hg

private def prepareSqrt (n : ℕ) : List Bool × Search := (n.bits,n,0,n+1)

private theorem prepareSqrt_poly : Poly prepareSqrt := by
  have p : Poly Nat.bits := ⟨PolyProgram.natAsList⟩
  unfold prepareSqrt
  fun_prop

/-- Integer square root runs in polynomial time on binary naturals. A binary search performs
one step per input bit and keeps both endpoints bounded by its starting values. -/
theorem poly_nat_sqrt : Poly Nat.sqrt := by
  have p := Poly.comp (f := fun s : Search => s.2.1) (Poly.comp Poly.fst Poly.snd)
    (Poly.comp sqrtLoop_poly prepareSqrt_poly)
  refine ⟨p.program.congr _ ?_⟩
  intro n
  change (n.bits.foldl (fun x b => sqrtStep (x,b)) (n,0,n+1)).2.1 = n.sqrt
  apply sqrtLoop_correct
  · exact Nat.zero_le _
  · exact (Nat.sqrt_le_self n).trans_lt (Nat.lt_succ_self _)
  · simpa only [Nat.sub_zero,Nat.size_eq_bits_len] using Nat.succ_le_of_lt (Nat.lt_size_self n)

end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins

theorem smudgeRadius_eq_floor (m chi : ℕ) :
    smudgeRadius m chi = ⌊Real.sqrt m * (chi : ℝ)⌋₊ := by
  have hEq : Real.sqrt m * (chi : ℝ) = Real.sqrt ((m*chi^2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  rw [hEq]
  symm
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).2
  constructor
  · apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast Nat.sqrt_le' (m*chi^2)
  · apply (Real.sqrt_lt (by positivity) (by positivity)).2
    exact_mod_cast (Nat.sqrt_lt'.1 (Nat.lt_succ_self ((m*chi^2).sqrt)))

@[fun_prop] theorem smudgeRadius_poly : Poly (fun a : ℕ × ℕ => smudgeRadius a.1 a.2) := by
  have h : Poly Nat.sqrt := poly_nat_sqrt
  unfold smudgeRadius
  simp only [pow_two]
  fun_prop

private def intervalCode (a : ℕ × ℕ × ℕ) : Str :=
  BeyondDS.tup [encNat a.1, encBin a.2.1, encBin a.2.2]

private def offsetIndex (a : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (a.1,2*smudgeRadius a.2.1 a.2.2+1)

@[fun_prop] private theorem poly_signedBits : Poly signedBits := by
  have hsign : Poly Signed.sign := ⟨PolyProgram.intSign⟩
  have habs : Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
  have hbin : Poly encBin := ⟨PolyProgram.natAsList⟩
  unfold signedBits
  fun_prop

@[fun_prop] private theorem poly_intOfNat : Poly (fun n : ℕ => (n : ℤ)) := ⟨PolyProgram.intOfNat⟩
@[fun_prop] private theorem poly_intSub : Poly (fun p : ℤ × ℤ => p.1-p.2) := ⟨PolyProgram.intSub⟩

private def smudgingPreprocess (w : Str) : Str :=
  let f := BeyondDS.untup w
  let R := smudgeRadius (decBin (f.getD 1 [])) (decBin (f.getD 2 []))
  BeyondDS.tup [f.getD 0 [],encBin (2*R+1)]

private theorem smudgingPreprocess_poly : PolyTimeComputable smudgingPreprocess := by
  have hbin : Poly encBin := ⟨PolyProgram.natAsList⟩
  apply stock_of_listPoly
  unfold smudgingPreprocess
  dsimp only
  fun_prop

private def smudgingSerialize (p : Str × Str) : Str :=
  let f := BeyondDS.untup p.1
  let R := smudgeRadius (decBin (f.getD 1 [])) (decBin (f.getD 2 []))
  signedBits ((decBin p.2 : ℤ)-(R : ℤ))

private theorem smudgingSerialize_poly : Poly smudgingSerialize := by
  unfold smudgingSerialize
  dsimp only
  fun_prop

/-- Exact finite-coin generation of the signed smudging samples, in polynomial time in the
security parameter and binary descriptions of the matrix dimension and smudging scale. -/
theorem pptSampler_finiteSmudging :
    PPTSampler intervalCode (fun a => (finiteSmudging a.2.1 a.2.2 a.1).map signedBits) := by
  have hd : PolyTimeOn intervalCode (sampleCode ∘ offsetIndex) := by
    refine ⟨smudgingPreprocess,smudgingPreprocess_poly,?_⟩
    rintro ⟨lam,m,chi⟩
    simp [smudgingPreprocess, intervalCode, sampleCode, offsetIndex]
  obtain ⟨M,p,hM,hLaw⟩ := pptSampler_modulo
  have hs : PPTSampler (sampleCode ∘ offsetIndex) (sampleLaw ∘ offsetIndex) :=
    ⟨M,p,hM,fun a => hLaw (offsetIndex a)⟩
  have hh := pptSampler_map_code smudgingSerialize smudgingSerialize_poly (pptSampler_recode _ _ _ hd hs)
  convert hh using 1
  funext (a : ℕ × ℕ × ℕ)
  rcases a with ⟨lam,m,chi⟩
  simp only [finiteSmudging,sampleLaw,Function.comp_apply,offsetIndex,PMF.map_comp,Function.comp_def]
  apply congrArg (fun f => (AvgPHETH.uniformDist (Nat.clog 2 (2*smudgeRadius m chi+1)+lam)).map f)
  funext coin
  simp [smudgingSerialize,intervalCode]

/-- Every implemented smudging draw stays inside the original closed integer interval. -/
theorem finiteSmudging_abs_le {m chi lam : ℕ} {z : ℤ} (h : z ∈ (finiteSmudging m chi lam).support) :
    |z| ≤ (smudgeRadius m chi : ℤ) := by
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  have h := Nat.mod_lt (decBin w) (by omega : 0 < 2*smudgeRadius m chi+1)
  rw [abs_le]
  omega

private noncomputable def offsetEquiv (R : ℕ) : Fin (2*R+1) ≃ ↥(Finset.Icc (-(R : ℤ)) (R : ℤ)) where
  toFun a := ⟨(a.val : ℤ)-R,Finset.mem_Icc.mpr (by have := a.isLt; omega)⟩
  invFun b := ⟨(b.val+R).toNat, by have := Finset.mem_Icc.mp b.property; omega⟩
  left_inv a := Fin.ext (by simp)
  right_inv b := Subtype.ext (by
    change (((b.val+R).toNat : ℕ) : ℤ)-R = b.val
    have := Finset.mem_Icc.mp b.property
    rw [Int.toNat_of_nonneg (by omega)]
    omega)

private theorem unifInt_eq_offset (R : ℕ) :
    unifInt R = (PMF.uniformOfFintype (Fin (2*R+1))).map (fun j => (j.val : ℤ)-R) := by
  classical
  let s := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let hs : s.Nonempty := ⟨0,Finset.mem_Icc.2 (by omega)⟩
  let e := offsetEquiv R
  let : Nonempty ↥s := ⟨e ⟨0,by omega⟩⟩
  have hsub : (PMF.uniformOfFintype ↥s).map Subtype.val = PMF.uniformOfFinset s hs := by
    ext x
    rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFinset_apply]
    by_cases hx : x ∈ s
    · rw [Finset.sum_eq_single ⟨x,hx⟩]
      · simp [hx]
      · intro j _ hj
        have hn : x ≠ j.val := fun he => hj (Subtype.ext he.symm)
        simp [hn]
      · simp
    · simp only [hx, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j _
      have hn : x ≠ j.val := fun he => hx (he ▸ j.property)
      simp [hn]
  unfold unifInt
  change MinSumClust.unifOr s 0 = _
  rw [MinSumClust.unifOr,dif_pos hs,← hsub,← map_uniform_equiv e,PMF.map_comp]
  rfl

/-- Every Boolean test of a finite smudging draw approximates the exact paper law within 2^-λ. -/
theorem finiteSmudging_test_error (m chi lam : ℕ) (test : ℤ → Bool) :
    |(((finiteSmudging m chi lam).map test) true).toReal -
      (((unifInt ⌊Real.sqrt m * (chi : ℝ)⌋₊).map test) true).toReal| ≤ (1 : ℝ)/(2^lam : ℕ) := by
  rw [← smudgeRadius_eq_floor,unifInt_eq_offset,finiteSmudging,PMF.map_comp,PMF.map_comp]
  let R := smudgeRadius m chi
  let : NeZero (2*R+1) := ⟨by omega⟩
  exact pmf_acceptance_coins_modulo_le (2*R+1) lam (fun a => test ((a.val : ℤ)-R))

end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins

theorem _root_.solution :
    PPTSampler (fun a : ℕ × ℕ × ℕ => BeyondDS.tup [encNat a.1,encBin a.2.1,encBin a.2.2])
      (fun a => (finiteSmudging a.2.1 a.2.2 a.1).map signedBits) ∧
    ∀ m chi lam : ℕ,
      smudgeRadius m chi = ⌊Real.sqrt m * (chi : ℝ)⌋₊ ∧
      (∀ z ∈ (finiteSmudging m chi lam).support, |z| ≤ (smudgeRadius m chi : ℤ)) ∧
      ∀ test : ℤ → Bool,
        |(((finiteSmudging m chi lam).map test) true).toReal -
          (((unifInt ⌊Real.sqrt m * (chi : ℝ)⌋₊).map test) true).toReal|
          ≤ (1 : ℝ)/(2^lam : ℕ) := by
  refine ⟨pptSampler_finiteSmudging, ?_⟩
  intro m chi lam
  exact ⟨smudgeRadius_eq_floor m chi, fun _ hz => finiteSmudging_abs_le hz,
    finiteSmudging_test_error m chi lam⟩

end PPSLattice.FiniteCoins

#print axioms solution
