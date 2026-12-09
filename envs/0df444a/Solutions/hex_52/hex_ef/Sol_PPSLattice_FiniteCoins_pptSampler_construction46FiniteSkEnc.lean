-- Prove2me | solution 1 for PPSLattice.FiniteCoins.pptSampler_construction46FiniteSkEnc
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T00:01:46.403632+00:00
-- url     : https://prove2.me/submissions/0829f62c-18b1-40b9-b288-e60f62bb963a

import Definitions.hex_88.hex_6f.Def_PPSLattice_Construction46FiniteGSetup
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_a0.hex_77.Def_PPSLattice_SEPRF_Efficient
import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Theorems.hex_57.hex_46.Thm_PPSLattice_FiniteCoins_finiteSmudging_properties
import Theorems.hex_f7.hex_9d.Thm_PPSLattice_FiniteCoins_finiteGuardTag_properties
open QAlgorithms.Complexity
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

namespace PPSLattice.FiniteCoins

private theorem iidVec_map {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) :
    (iidVec p n).map (fun v i => f (v i)) = iidVec (p.map f) n := by
  induction n with
  | zero =>
    simp only [iidVec, PMF.pure_map]
    congr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    apply congrArg (fun g => p.bind g)
    funext a
    rw [← ih, PMF.map_comp]
    apply congrArg (fun g => (iidVec p n).map g)
    funext v i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl



private def matrixSerialize (x : Str × Str) : Str :=
  let rowCode := (BeyondDS.untup x.1).getD 0 []
  let elemCode := (BeyondDS.untup rowCode).getD 0 []
  let qCode := (BeyondDS.untup elemCode).getD 1 []
  let width := Nat.clog 2 (decBin qCode)
  (BeyondDS.untup x.2).flatMap fun row =>
    (BeyondDS.untup row).flatMap fun word => boundedFixedBits qCode width (decBin word)

private theorem matrixSerialize_poly : Poly matrixSerialize := by
  unfold matrixSerialize
  dsimp only
  fun_prop

private def packRow {b : ℕ} (r : Fin b → Str) : Str := BeyondDS.tup (List.ofFn r)
private def packRows {a : ℕ} (v : Fin a → Str) : Str := BeyondDS.tup (List.ofFn v)

private theorem matrixSerialize_honest (q precision a b : ℕ) (mat : Fin a → Fin b → ℕ)
    (hMat : ∀ i j, mat i j % q = mat i j) :
    matrixSerialize (matrixCode (((precision,q),b),a),
       packRows (fun i => packRow (fun j => encBin (mat i j)))) =
      encMat q (Matrix.of fun i j => (mat i j : ZMod q)) := by
  have hq : Nat.clog 2 q ≤ (encBin q).length := by
    simpa using clog_decBin_le_length (encBin q)
  simp only [matrixSerialize, matrixCode, sampleCode, BeyondDS.untup_tup_checked, List.getD_cons_zero,
    List.getD_cons_succ, decBin_encBin_checked, packRows, packRow, encMat, encVec, Matrix.of_apply,
    ZMod.val_natCast, hMat]
  apply congrArg List.flatten
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def, BeyondDS.untup_tup_checked, List.flatMap, List.map_ofFn,
    decBin_encBin_checked, boundedFixedBits_of_le _ _ _ hq]

/-- Compiled matrix sampler. Both dimensions are unary in its input code, while the modulus is
binary. The output is directly the mission's row-major fixed-width code. -/
theorem pptSampler_finiteMatrix :
    PPTSampler matrixCode (fun cfg => (finiteMatrix cfg.1.1.2 cfg.1.1.1 cfg.2 cfg.1.2).map
      (encMat cfg.1.1.2)) := by
  have h₁ := pptSampler_iid_tuple sampleCode sampleLaw pptSampler_modulo
  have h₂ := pptSampler_iid_tuple _ _ h₁
  have h := pptSampler_map_code matrixSerialize matrixSerialize_poly h₂
  convert h using 1
  · rfl
  funext cfg
  rcases cfg with ⟨⟨⟨precision,q⟩,b⟩,a⟩
  change (finiteMatrix q precision a b).map (encMat q) =
    ((iidVec ((iidVec (sampleLaw (precision,q)) b).map packRow) a).map packRows).map
      (fun r => matrixSerialize (matrixCode (((precision,q),b),a),r))
  let p := AvgPHETH.uniformDist (Nat.clog 2 q + precision)
  let vals : Str → ℕ := fun w => decBin w % q
  let binCell : Str → Str := fun w => encBin (vals w)
  let modCell : Str → ZMod q := fun w => (vals w : ZMod q)
  change (((iidVec (iidVec (p.map modCell) b) a).map Matrix.of).map (encMat q)) =
    ((iidVec ((iidVec (p.map binCell) b).map packRow) a).map packRows).map
      (fun r => matrixSerialize (matrixCode (((precision,q),b),a),r))
  rw [← iidVec_map p modCell, ← iidVec_map p binCell]
  simp only [PMF.map_comp, Function.comp_def]
  rw [← iidVec_map (iidVec p b), ← iidVec_map (iidVec p b)]
  simp only [PMF.map_comp, Function.comp_def]
  apply congrArg (fun f => (iidVec (iidVec p b) a).map f)
  funext data
  symm
  apply matrixSerialize_honest
  intro i j
  exact Nat.mod_mod ..

end PPSLattice.FiniteCoins


set_option autoImplicit false

open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary

namespace PPSLattice

/-- Binary modular reduction has a uniform polynomial-time implementation. -/
@[fun_prop] theorem poly_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) :=
  ⟨PolyProgram.natMod⟩

/-- Binary modular addition in the order modulus, left operand, right operand. -/
theorem poly_mod_add : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.2.2) % x.1) := by
  fun_prop

/-- Binary modular multiplication in the order modulus, left operand, right operand. -/
theorem poly_mod_mul : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 * x.2.2) % x.1) := by
  fun_prop

/-- Binary modular subtraction for residue inputs smaller than the modulus. -/
theorem poly_mod_sub : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.1 - x.2.2) % x.1) := by
  fun_prop

end PPSLattice

set_option autoImplicit false

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

private theorem add_bits_length_le (a b : ℕ) :
    (a + b).bits.length ≤ max a.bits.length b.bits.length + 1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  let k := max a.size b.size
  have ha : a < 2 ^ k :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ k :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  change a + b < 2 ^ (k + 1)
  rw [pow_succ]
  omega

/-- Summing a binary-encoded list of natural numbers has a uniform
polynomial-time Boolean-stack implementation. -/
theorem poly_nat_sum : Poly (List.sum : List ℕ → ℕ) := by
  let F := PolyProgram.natAdd.listFoldLinear 0 1 (fun b a => by
    change (b + a).bits.length ≤ b.bits.length + 1 * (2 * a.bits.length + 1)
    have h := add_bits_length_le b a
    omega)
  let Z : PolyProgram (encodeList Nat.bits) Nat.bits (fun _ : List ℕ => 0) :=
    PolyProgram.constant (encodeList Nat.bits) Nat.bits 0
  let I := PolyProgram.identity (encodeList Nat.bits)
  exact ⟨((I.fanout Z).comp F).congr _ (fun _ => List.sum_eq_foldl_nat.symm)⟩

end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Clock := List Bool

private theorem poly_rationalProd : Poly (List.prod : List ℚ → ℚ) := ⟨PolyProgram.ratProd⟩

private theorem poly_rationalSum : Poly (List.sum : List ℚ → ℚ) := ⟨PolyProgram.ratSum⟩

private theorem poly_clockTake : Poly (fun p : Clock × ℕ => p.1.take p.2) :=
  ⟨PolyProgram.listTake encodeBool false⟩

private theorem poly_ratPowClock : Poly (fun p : ℚ × Clock => p.1 ^ p.2.length) := by
  have hMap : Poly (fun p : ℚ × Clock => p.2.map fun _ => p.1) :=
    Poly.list_map (show Poly (fun p : (ℚ × Clock) × Bool => p.1.1) by fun_prop) Poly.snd
  refine ⟨(Poly.comp (f := List.prod) poly_rationalProd hMap).program.congr _ ?_⟩
  intro p
  induction p.2 with
  | nil => simp
  | cons _ bs ih => simpa [List.prod_cons, pow_succ', List.length_cons] using congrArg (p.1 * ·) ih

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

private theorem poly_ratFactorialClock : Poly (fun p : Clock => (p.length.factorial : ℚ)) := by
  have hFactors : Poly (fun p : Clock => (List.range p.length).map fun i => ((i+1 : ℕ) : ℚ)) := by
    apply Poly.list_map _ (show Poly (fun p : Clock => List.range p.length) from Poly.list_indices)
    fun_prop
  refine ⟨(Poly.comp (f := List.prod) poly_rationalProd hFactors).program.congr _ ?_⟩
  intro p
  rw [map_range_eq_ofFn, Fin.prod_ofFn]
  have h := Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i+1 : ℕ) : ℚ)) p.length
  rw [h, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

private def rationalTaylorTerm (p : (ℚ × Clock) × ℕ) : ℚ :=
  let pre :=  p.1.2.take p.2
  p.1.1 ^ pre.length / (pre.length.factorial : ℚ)

private theorem poly_rationalTaylorTerm : Poly rationalTaylorTerm := by
  have hPre : Poly (fun p : (ℚ × Clock) × ℕ => p.1.2.take p.2) :=
    Poly.comp (f := fun p : Clock × ℕ => p.1.take p.2)
      (g := fun p : (ℚ × Clock) × ℕ => (p.1.2, p.2)) poly_clockTake (by fun_prop)
  have hFact : Poly (fun p : (ℚ × Clock) × ℕ => ((p.1.2.take p.2).length.factorial : ℚ)) :=
    Poly.comp (f := fun p : Clock => (p.length.factorial : ℚ)) poly_ratFactorialClock hPre
  have hPow : Poly (fun p : (ℚ × Clock) × ℕ => p.1.1 ^ (p.1.2.take p.2).length) :=
    Poly.comp (f := fun p : ℚ × Clock => p.1 ^ p.2.length) poly_ratPowClock
      (Poly.pair (by fun_prop) hPre)
  exact Poly.comp (f := fun p : ℚ × ℚ => p.1 / p.2) Poly.rat_div (Poly.pair hPow hFact)

private theorem poly_rationalTaylorClock : Poly (fun p : ℚ × Clock => rationalTaylor p.1 p.2.length) := by
  have hi : Poly (fun p : ℚ × Clock => List.range p.2.length) :=
    Poly.comp (f := fun p : Clock => List.range p.length) Poly.list_indices Poly.snd
  have hw : Poly (fun p : ℚ × Clock =>
      (List.range p.2.length).map (fun i => rationalTaylorTerm (p,i))) :=
    Poly.list_map poly_rationalTaylorTerm hi
  refine ⟨(Poly.comp (f := List.sum) poly_rationalSum hw).program.congr _ ?_⟩
  intro p
  rw [map_range_eq_ofFn, Fin.sum_ofFn]
  unfold rationalTaylor
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => p.1 ^ i / (i.factorial : ℚ)) p.2.length]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (p.2.take i.val).length = i.val := by
    simp
  change p.1 ^ (p.2.take i.val).length / ((p.2.take i.val).length.factorial : ℚ) = _
  rw [hi]

private theorem poly_ratClamp : Poly ratClamp := by
  unfold ratClamp
  have hlo : Poly (fun x : ℚ => min 1 x) := by
    have he : (fun x : ℚ => min 1 x) = (fun x : ℚ => if x ≤ 1 then x else 1) := by
      funext x
      by_cases h : x ≤ 1
      · simp [min_eq_right h, h]
      · simp [min_eq_left (le_of_not_ge h), h]
    rw [he]
    exact Poly.ite_prop (by fun_prop) Poly.identity (Automatic.Poly.const (1 : ℚ))
  have hhi : Poly (fun x : ℚ => max 0 x) := by
    have he : (fun x : ℚ => max 0 x) = (fun x : ℚ => if 0 ≤ x then x else 0) := by
      funext x
      by_cases h : 0 ≤ x
      · simp [max_eq_right h, h]
      · simp [max_eq_left (le_of_not_ge h), h]
    rw [he]
    exact Poly.ite_prop (by fun_prop) Poly.identity (Automatic.Poly.const (0 : ℚ))
  exact Poly.comp (f := fun x : ℚ => max 0 x) hhi hlo

/-- The rational approximation, with scale and precision supplied as lengths
of unary clocks, has a stock Boolean-stack polynomial-time implementation. -/
theorem rationalExpNegative_clock_poly :
    Poly (fun p : ℚ × Clock × Clock => rationalExpNegative p.1 p.2.1.length p.2.2.length) := by
  let fullClock : ℚ × Clock × Clock → Clock := fun p => p.2.2 ++ p.2.1 ++ [false,false]
  have hc : Poly fullClock := by unfold fullClock; fun_prop
  have harg : Poly (fun p : ℚ × Clock × Clock => -p.1 / (p.2.1.length : ℚ)) := by fun_prop
  have ht := Poly.comp (f := fun p : ℚ × Clock => rationalTaylor p.1 p.2.length)
    poly_rationalTaylorClock (Poly.pair harg hc)
  have hcl := Poly.comp (f := ratClamp) poly_ratClamp ht
  have hp := Poly.comp (f := fun p : ℚ × Clock => p.1 ^ p.2.length)
    poly_ratPowClock (Poly.pair hcl (show Poly (fun p : ℚ × Clock × Clock => p.2.1) by fun_prop))
  exact ⟨hp.program.congr _ (fun p => by simp [rationalExpNegative, fullClock, Nat.add_assoc])⟩

end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

private abbrev ChoiceState := ℕ × ℕ × Bool

private def choiceStep (p : ChoiceState × ℕ) : ChoiceState :=
  if p.1.2.2 then p.1 else
    if p.1.2.1 < p.2 then (p.1.1,p.1.2.1,true)
    else (p.1.1+1,p.1.2.1-p.2,false)

private theorem poly_choiceStep : Poly choiceStep := by
  unfold choiceStep
  fun_prop

private theorem bits_length_add_one_le (n : ℕ) :
    (n+1).bits.length ≤ n.bits.length+1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  rw [pow_succ]
  have h := Nat.lt_size_self n
  have hpos : 0 < 2^n.size := by positivity
  omega

private theorem choiceStep_length (s : ChoiceState) (w : ℕ) :
    (enc (choiceStep (s,w))).length ≤ (enc s).length + 2 := by
  have h (a : ChoiceState) : (enc a).length =
      2*a.1.bits.length + 2*a.2.1.bits.length + 3 := by
    change (encodePair Nat.bits (encodePair Nat.bits encodeBool) a).length = _
    simp only [encodePair_length, encodeBool, List.length_cons, List.length_nil]
    omega
  rw [h,h]
  unfold choiceStep
  split
  · dsimp; omega
  · split
    · dsimp; omega
    · dsimp
      have h1 := bits_length_add_one_le s.1
      have h2 : (s.2.1-w).bits.length ≤ s.2.1.bits.length := by
        simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (Nat.sub_le s.2.1 w)
      omega

private theorem choiceFold_done (ws : List ℕ) (i r : ℕ) :
    ws.foldl (fun s w => choiceStep (s,w)) (i,r,true) = (i,r,true) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [choiceStep] using ih

private theorem choiceFold_index (ws : List ℕ) (i r : ℕ) :
    (ws.foldl (fun s w => choiceStep (s,w)) (i,r,false)).1 = i + weightedChoice ws r := by
  induction ws generalizing i r with
  | nil => simp [weightedChoice]
  | cons w ws ih =>
    by_cases h : r < w
    · have hs : choiceStep ((i,r,false),w) = (i,r,true) := by simp [choiceStep,h]
      rw [List.foldl_cons, hs, choiceFold_done]
      simp [weightedChoice,h]
    · have hs : choiceStep ((i,r,false),w) = (i+1,r-w,false) := by simp [choiceStep,h]
      rw [List.foldl_cons, hs, ih]
      simp [weightedChoice,h,Nat.add_assoc]

/-- The unranking function for cumulative integer weights is realized by a
uniform polynomial-time Boolean-stack program with binary tickets and weights. -/
theorem weightedChoice_poly : Poly (fun p : List ℕ × ℕ => weightedChoice p.1 p.2) := by
  have hFold : Poly (fun p : List ℕ × ChoiceState => p.1.foldl (fun s w => choiceStep (s,w)) p.2) :=
    ⟨poly_choiceStep.program.listFoldLinear 0 2 (fun s w => by
      have h := choiceStep_length s w
      change (enc (choiceStep (s,w))).length ≤ (enc s).length + 2*(2*w.bits.length+1)
      omega)⟩
  let prepare : List ℕ × ℕ → List ℕ × ChoiceState := fun p => (p.1,0,p.2,false)
  have hprepare : Poly prepare := by unfold prepare; fun_prop
  have hP := Poly.comp (f := fun x : ChoiceState => x.1) Poly.fst (Poly.comp hFold hprepare)
  exact ⟨hP.program.congr _ (fun p => by
    change (p.1.foldl (fun s w => choiceStep (s,w)) (0,p.2,false)).1 = _
    simpa only [zero_add] using choiceFold_index p.1 0 p.2)⟩

end PPSLattice

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace PPSLattice
theorem poly_wordValue : Poly (Word.value : List Bool → ℕ) :=
  ⟨BooleanLists.valueProgram⟩

private theorem poly_floorMagnitude : Poly floorMagnitude := by
  have hnum : Poly (fun x : ℚ => x.num.natAbs) :=
    ⟨PolyProgram.ratNum.comp PolyProgram.intAbs⟩
  have hden : Poly (fun x : ℚ => x.den) := ⟨PolyProgram.ratDen⟩
  exact Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2)
    ⟨PolyProgram.natDiv⟩ (Poly.pair hnum hden)

private theorem poly_powTwoClock : Poly (fun xs : Clock => 2^xs.length) := by
  have hMap : Poly (fun xs : Clock => xs.map fun _ => false) := by
    apply Poly.list_map _ Poly.identity
    fun_prop
  have hAppend : Poly (fun xs : Clock => (xs.map fun _ => false) ++ [true]) :=
    Poly.comp (f := fun p : Clock × Clock => p.1 ++ p.2) Poly.list_append
      (Poly.pair hMap (Automatic.Poly.const ([true] : Clock)))
  refine ⟨(Poly.comp (f := Word.value) poly_wordValue hAppend).program.congr _ ?_⟩
  intro xs
  have hz : Word.value (xs.map fun _ => false) = 0 := (Word.value_zero _).2 (by simp)
  rw [Word.value_append, hz]
  simp

theorem integerExpNegative_clock_poly :
    Poly (fun p : ℚ × Clock × Clock => integerExpNegative p.1 p.2.1.length p.2.2.length) := by
  have hscaleN : Poly (fun p : ℚ × Clock × Clock => 2^p.2.2.length) :=
    Poly.comp (f := fun xs : Clock => 2^xs.length) poly_powTwoClock (by fun_prop)
  have hscale := Poly.comp (f := fun n : ℕ => (n : ℚ)) Poly.rat_ofNat hscaleN
  have ht := Poly.comp (f := fun p : ℚ × ℚ => p.1 * p.2) Poly.rat_mul
    (Poly.pair hscale rationalExpNegative_clock_poly)
  exact ⟨(Poly.comp (f := floorMagnitude) poly_floorMagnitude ht).program.congr _ (by
    intro p
    simp [integerExpNegative])⟩

private def tableClock (xs : Clock) : Clock := xs ++ xs ++ [false]

private def scaleClock (xs : Clock) : Clock := (xs.flatMap fun _ => xs) ++ [false]

private theorem tableClock_length (xs : Clock) : (tableClock xs).length = 2 * xs.length + 1 := by
  simp [tableClock, two_mul, Nat.add_assoc]

private theorem scaleClock_length (xs : Clock) : (scaleClock xs).length = xs.length^2+1 := by
  have h : ∀ ys : Clock, (ys.flatMap fun _ => xs).length = ys.length * xs.length := by
    intro ys
    induction ys with
    | nil => simp
    | cons _ ys ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp [scaleClock,h,pow_two]

private theorem poly_tableClock : Poly tableClock := by unfold tableClock; fun_prop

private theorem poly_scaleClock : Poly scaleClock := by
  have hflat : Poly (fun xs : Clock => xs.flatMap fun _ => xs) :=
    Poly.list_flatMap (show Poly (fun p : Clock × Bool => p.1) from Poly.fst) Poly.identity
  exact Poly.comp (f := fun p : Clock × Clock => p.1 ++ p.2) Poly.list_append
    (Poly.pair hflat (Automatic.Poly.const ([false] : Clock)))

private abbrev WeightRequest := ℕ × Clock × Clock

private theorem poly_gaussianMagnitude :
    Poly (fun p : WeightRequest × ℕ => gaussianMagnitude p.1.1 p.1.2.1.length p.2) := by
  unfold gaussianMagnitude
  simp only [pow_two]
  fun_prop

theorem gaussianWeights_clock_poly :
    Poly (fun p : WeightRequest => gaussianWeights p.1 p.2.1.length p.2.2.length) := by
  have htab : Poly (fun p : WeightRequest => tableClock p.2.1) :=
    Poly.comp (f := tableClock) poly_tableClock (by fun_prop)
  have hpos := Poly.comp (f := fun xs : Clock => List.range xs.length) Poly.list_indices htab
  have hscale : Poly (fun p : WeightRequest × ℕ => scaleClock p.1.2.1) :=
    Poly.comp (f := scaleClock) poly_scaleClock (by fun_prop)
  have hwgt := Poly.comp (f := fun p : ℚ × Clock × Clock =>
      integerExpNegative p.1 p.2.1.length p.2.2.length) integerExpNegative_clock_poly
      (Poly.pair poly_gaussianMagnitude
        (Poly.pair hscale (show Poly (fun p : WeightRequest × ℕ => p.1.2.2) by fun_prop)))
  let w (p : WeightRequest) (i : ℕ) :=
    integerExpNegative (gaussianMagnitude p.1 p.2.1.length i)
      (scaleClock p.2.1).length p.2.2.length
  have hn : Poly (fun p : WeightRequest × ℕ => w p.1 p.2) := hwgt
  exact ⟨(Poly.list_map (f := w) hn hpos).program.congr _ (fun p => by
    simp [w,gaussianWeights,tableClock_length,scaleClock_length])⟩

theorem scalarGaussianOffset_clock_poly :
    Poly (fun p : WeightRequest × Clock =>
      scalarGaussianOffset p.1.1 p.1.2.1.length p.1.2.2.length (Word.value p.2)) := by
  have hw := Poly.comp (f := fun p : WeightRequest => gaussianWeights p.1 p.2.1.length p.2.2.length)
    gaussianWeights_clock_poly (Poly.fst (α:=WeightRequest) (β:=Clock))
  have ht := Poly.comp (f := Word.value) poly_wordValue (Poly.snd (α:=WeightRequest) (β:=Clock))
  have hsum := Poly.comp (f := List.sum) poly_nat_sum hw
  have hrem := Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair ht hsum)
  exact Poly.comp weightedChoice_poly (Poly.pair hw hrem)
end PPSLattice

namespace PPSLattice.FiniteCoins
private theorem compose_stock {f g : Str → Str} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun w => f (g w)) :=
  stock_of_listPoly (Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hf)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hg))

theorem pptSampler_map {ι : Type} {code : ι → Str} {law : ι → PMF Str} (f : Str → Str)
    (hf : PolyTimeComputable f) (h : PPTSampler code law) : PPTSampler code (fun a => (law a).map f) := by
  obtain ⟨M, p, hM, hAgree⟩ := h
  refine ⟨fun w => f (M w), p, compose_stock hf hM, ?_⟩
  intro a
  change (law a).map f = _
  rw [hAgree a, PMF.map_comp]
  rfl

private def runWithCoins (M : Str → Str) (x coins : Str) : Str := M (BeyondDS.tup [x,coins])

private def pairSampler (M N : Str → Str) (clock : Polynomial ℕ) (input : Str) : Str :=
  let f := BeyondDS.untup input
  let x := f.getD 0 []
  let bits := f.getD 1 []
  let k := clock.eval x.length
  BeyondDS.tup [runWithCoins M x (bits.take k), runWithCoins N x (bits.drop k)]

private theorem pairSampler_poly (M N : Str → Str) (clock : Polynomial ℕ) (hM : PolyTimeComputable M)
    (hN : PolyTimeComputable N) : PolyTimeComputable (pairSampler M N clock) := by
  have pM := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  have pN := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hN
  have hp : Poly (pairSampler M N clock) := by
    unfold pairSampler runWithCoins
    dsimp only
    fun_prop
  exact ⟨((BooleanLists.packProgram.comp hp.program).comp BooleanLists.unpackProgram).stock⟩

/-- Independent sampler laws on the same input can use a single coin budget, the sum of the
individual budgets. Their outputs are returned as one self-delimiting pair. -/
theorem pptSampler_tuple_two {ι : Type} (code : ι → Str) (law₁ law₂ : ι → PMF Str)
    (h₁ : PPTSampler code law₁) (h₂ : PPTSampler code law₂) :
    PPTSampler code (fun a => (law₁ a).bind fun l => (law₂ a).map fun r => BeyondDS.tup [l,r]) := by
  obtain ⟨M, p, hM, eqM⟩ := h₁
  obtain ⟨N, q, hN, eqN⟩ := h₂
  refine ⟨pairSampler M N p, p + q, pairSampler_poly M N p hM hN, ?_⟩
  intro a
  let x := code a
  let n := p.eval x.length
  let k := q.eval x.length
  let f := fun coin : Str => pairSampler M N p (BeyondDS.tup [x,coin])
  let experiment (width : ℕ) : PMF Str := (AvgPHETH.uniformDist width).map f
  have eM : law₁ a = (AvgPHETH.uniformDist n).map (runWithCoins M x) := by
    rw [eqM a, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  have eN : law₂ a = (AvgPHETH.uniformDist k).map (runWithCoins N x) := by
    rw [eqN a, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  have hClock : (p+q).eval x.length = n+k := Polynomial.eval_add
  have hx : experiment ((p+q).eval x.length) =
      (PMF.uniformOfFintype (Fin ((p+q).eval x.length) → Bool)).map
        (fun c => pairSampler M N p (BeyondDS.tup [x, List.ofFn c])) := by
    simp only [experiment, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  refine Eq.trans ?_ hx
  change ((law₁ a).bind fun l => (law₂ a).map fun r => BeyondDS.tup [l,r]) = _
  rw [eM, eN]
  rw [hClock]
  change _ = (AvgPHETH.uniformDist (n+k)).map f
  rw [← uniformDist_bind_append, PMF.map_bind]
  simp only [PMF.bind_map, PMF.map_comp, AvgPHETH.uniformDist, Function.comp_def]
  apply congrArg (fun g => (PMF.uniformOfFintype (Fin n → Bool)).bind g)
  funext left
  apply congrArg (fun g => (PMF.uniformOfFintype (Fin k → Bool)).map g)
  funext right
  dsimp [f, pairSampler]
  simp only [BeyondDS.untup_tup_checked, List.getD_cons_zero, List.getD_cons_succ]
  have hTake : ((List.ofFn left) ++ (List.ofFn right)).take n = List.ofFn left := by
    simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn left) (l₂ := List.ofFn right))
  have hDrop : ((List.ofFn left) ++ (List.ofFn right)).drop n = List.ofFn right := by
    simpa only [List.length_ofFn] using (List.drop_left (l₁ := List.ofFn left) (l₂ := List.ofFn right))
  rw [hTake, hDrop]
end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def runChain (M N : Str → Str) (p q : Polynomial ℕ) (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let x := fields.getD 0 []
  let tape := fields.getD 1 []
  let n := p.eval x.length
  let mid := M (BeyondDS.tup [x,tape.take n])
  let y := BeyondDS.tup [x,mid]
  let coins := (tape.drop n).take (q.eval y.length)
  N (BeyondDS.tup [y,coins])

private theorem runChain_poly (M N : Str → Str) (p q : Polynomial ℕ)
    (hM : PolyTimeComputable M) (hN : PolyTimeComputable N) : PolyTimeComputable (runChain M N p q) := by
  have hM' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  have hN' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hN
  apply stock_of_listPoly
  unfold runChain
  dsimp only
  fun_prop

private theorem tuple_length_pair (s t : Str) :
    (BeyondDS.tup [s,t]).length = 2*s.length+2*t.length+4 := by
  simp only [BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil]
  omega

/-- The exact sequential composition of randomized polynomial-time samplers remains a
single-tape PPT sampler. The second program can read both the original input and the first output. -/
theorem pptSampler_bind {ι : Type} (code : ι → Str) (law₁ : ι → PMF Str) (law₂ : ι → Str → PMF Str)
    (h₁ : PPTSampler code law₁)
    (h₂ : PPTSampler (fun a : ι × Str => BeyondDS.tup [code a.1,a.2]) (fun a => law₂ a.1 a.2)) :
    PPTSampler code (fun a => (law₁ a).bind (law₂ a)) := by
  obtain ⟨M,p,hM,eqM⟩ := h₁
  obtain ⟨N,q,hN,eqN⟩ := h₂
  have hLenM : PolyTimeOn (id : Str → Str) M := ⟨M,hM,fun _ => rfl⟩
  obtain ⟨c,hc⟩ := hLenM.outputLength_le_pow_of_inputLength_le_pow (fun x => x.length+2) 1
    (fun _ => by omega) (fun _ => by simp)
  let R : Polynomial ℕ := 2*Polynomial.X + 2*((2*Polynomial.X + 2*p + 6)^c) + 4
  let Q := q.comp R
  refine ⟨runChain M N p q,p+Q,runChain_poly M N p q hM hN,?_⟩
  intro a
  let x := code a
  let n := p.eval x.length
  let m := Q.eval x.length
  let ex := fun coin => runChain M N p q (BeyondDS.tup [x,coin])
  let exp (b : ℕ) := (AvgPHETH.uniformDist b).map ex
  have hex : exp ((p+Q).eval x.length) =
      (PMF.uniformOfFintype (Fin ((p+Q).eval x.length) → Bool)).map
        (fun bits => runChain M N p q (BeyondDS.tup [x,List.ofFn bits])) := by
    simp only [exp, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  refine Eq.trans ?_ hex
  have hsum : (p+Q).eval x.length = n+m := Polynomial.eval_add
  rw [hsum]
  have h₀ : law₁ a = (AvgPHETH.uniformDist n).map (fun l => M (BeyondDS.tup [x,l])) := by
    rw [eqM a, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  change (law₁ a).bind (law₂ a) = (AvgPHETH.uniformDist (n+m)).map ex
  rw [h₀, PMF.bind_map, ← uniformDist_bind_append, PMF.map_bind]
  have hUniform : AvgPHETH.uniformDist n =
      (PMF.uniformOfFintype (Fin n → Bool)).map List.ofFn := rfl
  rw [hUniform, PMF.bind_map, PMF.bind_map]
  apply congrArg (fun f => (PMF.uniformOfFintype (Fin n → Bool)).bind f)
  funext bits
  let l : Str := List.ofFn bits
  let y := BeyondDS.tup [x,M (BeyondDS.tup [x,l])]
  have hL : l.length = n := List.length_ofFn
  have hB : q.eval y.length ≤ m := by
    have hm : (M (BeyondDS.tup [x,l])).length ≤ (2*x.length+2*n+6)^c := by
      simpa only [id_eq, tuple_length_pair, hL, Nat.add_assoc, show 4+2=6 from rfl] using
        hc (BeyondDS.tup [x,l])
    dsimp only [m,Q]
    rw [Polynomial.eval_comp]
    apply eval_mono_nat
    simp only [R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
      Polynomial.eval_X,y,tuple_length_pair]
    change 2*x.length+2*(M (BeyondDS.tup [x,l])).length+4 ≤ 2*x.length+2*(2*x.length+2*n+6)^c+4
    omega
  have ht : ∀ r : Str, ex (l++r) = N (BeyondDS.tup [y,r.take (q.eval y.length)]) := by
    intro r
    have hTake : (l++r).take (p.eval x.length) = l := List.take_left' hL
    have hDrop : (l++r).drop (p.eval x.length) = r := List.drop_left' hL
    simp only [ex,runChain,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
      hTake,hDrop,y]
  change law₂ a (M (BeyondDS.tup [x,l])) =
    (((AvgPHETH.uniformDist m).map fun r => l ++ r).map ex)
  rw [PMF.map_comp]
  have ht' : ex ∘ (fun r : Str => l++r) =
      (fun r => N (BeyondDS.tup [y,r])) ∘ (fun r => r.take (q.eval y.length)) := funext ht
  rw [ht', ← PMF.map_comp, uniformDist_take _ _ hB, AvgPHETH.uniformDist, PMF.map_comp]
  exact eqN (a,M (BeyondDS.tup [x,l]))

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def uniformMachine (len : Str → Str) (w : Str) : Str :=
  let f := BeyondDS.untup w
  (f.getD 1 []).take (BeyondDS.decNat (len (f.getD 0 [])))

private theorem uniformMachine_poly (len : Str → Str) (h : PolyTimeComputable len) :
    PolyTimeComputable (uniformMachine len) := by
  have hL := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable h
  apply stock_of_listPoly
  unfold uniformMachine
  dsimp only
  fun_prop

/-- Draw exactly the requested uniform number of bits when its unary description is
computable in polynomial time from the input code. A fixed polynomial tape covers every input. -/
theorem pptSampler_uniform_of_unary {ι : Type} (code : ι → Str) (len : ι → ℕ)
    (hLen : PolyTimeOn code (fun a => encNat (len a))) :
    PPTSampler code (fun a => AvgPHETH.uniformDist (len a)) := by
  let base (a : ι) := (code a).length+2
  obtain ⟨c,hc⟩ := hLen.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun a => by dsimp [base]; omega) (fun a => by simp [base])
  obtain ⟨M,hM,heq⟩ := hLen
  let p : Polynomial ℕ := (Polynomial.X+2)^c
  refine ⟨uniformMachine M,p,uniformMachine_poly M hM,?_⟩
  intro a
  let x := code a
  let B := p.eval x.length
  have hl : len a ≤ B := by
    have h := hc a
    simp only [encNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at h
    have hB : B = (base a)^c := by
      simp [B,p,x,base]
    rw [hB]
    omega
  have hPoint : ∀ w : Str, uniformMachine M (BeyondDS.tup [x,w]) = w.take (len a) := by
    intro w
    have hx : M x = encNat (len a) := heq a
    simp [uniformMachine,hx]
  change AvgPHETH.uniformDist (len a) = _
  rw [← uniformDist_take (len a) B hl,AvgPHETH.uniformDist,PMF.map_comp]
  apply congrArg (fun f => (PMF.uniformOfFintype (Fin B → Bool)).map f)
  funext w
  exact (hPoint (List.ofFn w)).symm

/-- A deterministic polynomial-time algorithm is an exact sampler with no coins. -/
theorem pptSampler_pure {ι : Type} (code out : ι → Str) (h : PolyTimeOn code out) :
    PPTSampler code (fun a => PMF.pure (out a)) := by
  obtain ⟨M,hM,hEq⟩ := h
  let f : Str → Str := fun w => M ((BeyondDS.untup w).getD 0 [])
  have hf : PolyTimeComputable f := by
    have hMp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
    apply stock_of_listPoly
    unfold f
    fun_prop
  refine ⟨f,0,hf,?_⟩
  intro a
  change PMF.pure (out a) = _
  have he : (fun c : Fin ((0 : Polynomial ℕ).eval (code a).length) → Bool =>
      f (BeyondDS.tup [code a,List.ofFn c])) =
      Function.const _ (out a) := by
    funext c
    simp [f,hEq a]
  rw [he,PMF.map_const]

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def residueOfSignedCode (q : ℕ) (w : Str) : ℕ :=
  let v := decBin (w.drop 1) % q
  if w.getD 0 false then (q-v)%q else v

@[fun_prop] private theorem residueOfSignedCode_poly : Poly (fun x : ℕ × Str => residueOfSignedCode x.1 x.2) := by
  unfold residueOfSignedCode
  dsimp only
  fun_prop

private theorem residueOfSignedCode_eq {q : ℕ} [NeZero q] (z : ℤ) :
    residueOfSignedCode q (signedBits z) = (z : ZMod q).val := by
  simp only [residueOfSignedCode,signedBits,List.drop_succ_cons,List.drop_zero,List.getD_cons_zero,
    decBin_encBin_checked,Signed.sign]
  by_cases h : z < 0
  · simp only [decide_eq_true_eq,if_pos h]
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hn : q ≥ z.natAbs % q := (Nat.mod_lt _ hq).le
    have hInt : (((q - z.natAbs % q) % q : ℕ) : ℤ) = z % (q : ℤ) := by
      rw [Int.natCast_emod,Nat.cast_sub hn,Int.natCast_emod]
      have h₁ := Int.sub_emod (q : ℤ) (z.natAbs : ℤ) (q : ℤ)
      have h₂ := Int.sub_emod (q : ℤ) ((z.natAbs : ℤ) % q) (q : ℤ)
      rw [Int.emod_emod] at h₂
      rw [h₂,← h₁,← Int.neg_emod_eq_sub_emod,Int.ofNat_natAbs_of_nonpos h.le,neg_neg]
    exact_mod_cast hInt.trans (ZMod.val_intCast z).symm
  · simp only [decide_eq_true_eq,if_neg h]
    have hz : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by omega)
    have he : ((z.natAbs : ℕ) : ZMod q) = (z : ZMod q) := by
      rw [← hz,Int.cast_natCast,Int.natAbs_natCast]
    rw [← he, ZMod.val_natCast]

/-- Encode all sampled signed words as their fixed-width, canonical residues. -/
def packSignedResidues (qCode sample : Str) : Str :=
  let q := decBin qCode
  (BeyondDS.untup sample).flatMap fun w =>
    boundedFixedBits qCode (Nat.clog 2 q) (residueOfSignedCode q w)

@[fun_prop] private theorem packSignedResidues_poly : Poly (fun x : Str × Str => packSignedResidues x.1 x.2) := by
  unfold packSignedResidues
  dsimp only
  fun_prop

private theorem packSignedResidues_honest (q k : ℕ) (v : Fin k → ℤ) :
    packSignedResidues (encBin q) (BeyondDS.tup (List.ofFn fun i => signedBits (v i))) =
      encVec q (fun i => (v i : ZMod q)) := by
  have hb : Nat.clog 2 q ≤ (encBin q).length := by simpa using clog_decBin_le_length (encBin q)
  simp only [packSignedResidues,decBin_encBin_checked,BeyondDS.untup_tup_checked,encVec,
    List.flatMap,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply,boundedFixedBits_of_le _ _ _ hb]
  by_cases hz : q = 0
  · simp [hz,AvoidPlast.fixedBits]
  · let : NeZero q := ⟨hz⟩
    rw [residueOfSignedCode_eq]

private theorem iidVec_map_signed (p : PMF ℤ) (n : ℕ) :
    (iidVec p n).map (fun f i => signedBits (f i)) = iidVec (p.map signedBits) n := by
  induction n with
  | zero =>
    simp only [iidVec,PMF.pure_map]
    congr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
    apply congrArg (fun f => p.bind f)
    funext a
    rw [← ih,PMF.map_comp]
    apply congrArg (fun f => (iidVec p n).map f)
    funext v i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- A signed scalar sampler with binary output lifts to the mission's encoded vector of
independent field residues. The repetition count is unary and the modulus binary. -/
theorem pptSampler_iid_signed_residues {ι : Type} (code : ι → Str) (law : ι → PMF ℤ)
    (h : PPTSampler code (fun a => (law a).map signedBits)) :
    PPTSampler (fun a : ι × ℕ × ℕ => BeyondDS.tup [BeyondDS.tup [code a.1,encNat a.2.1],encBin a.2.2])
      (fun a => (iidVec (law a.1) a.2.1).map fun v => encVec a.2.2 (fun i => (v i : ZMod a.2.2))) := by
  let input (a : ι × ℕ × ℕ) := BeyondDS.tup [BeyondDS.tup [code a.1,encNat a.2.1],encBin a.2.2]
  let extract (a : ι × ℕ × ℕ) := BeyondDS.tup [code a.1,encNat a.2.1]
  let one (w : Str) := (BeyondDS.untup w).getD 0 []
  have prep : PolyTimeOn input extract := by
    refine ⟨one,?_,?_⟩
    · apply stock_of_listPoly
      unfold one
      fun_prop
    · intro a; simp [one,input,extract]
  obtain ⟨M,p,hM,hEq⟩ := pptSampler_iid_tuple code _ h
  let lawPacked (a : ι × ℕ × ℕ) :=
    (iidVec ((law a.1).map signedBits) a.2.1).map fun v => BeyondDS.tup (List.ofFn v)
  have hPacked : PPTSampler extract lawPacked := ⟨M,p,hM,fun a => hEq (a.1,a.2.1)⟩
  let out (x : Str × Str) := packSignedResidues ((BeyondDS.untup x.1).getD 1 []) x.2
  have outPoly : Poly out := by
    unfold out
    fun_prop
  have hMapped := pptSampler_map_code out outPoly (pptSampler_recode _ _ _ prep hPacked)
  convert hMapped using 1
  funext a
  simp only [lawPacked,← iidVec_map_signed,PMF.map_comp,Function.comp_def]
  apply congrArg (fun f => (iidVec (law a.1) a.2.1).map f)
  funext v
  simpa [out,input] using (packSignedResidues_honest a.2.2 a.2.1 v).symm

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace PPSLattice.FiniteCoins

private theorem pptSampler_finiteSmudging :
    PPTSampler (fun a : ℕ × ℕ × ℕ => BeyondDS.tup [encNat a.1,encBin a.2.1,encBin a.2.2])
      (fun a => (finiteSmudging a.2.1 a.2.2 a.1).map signedBits) :=
  finiteSmudging_properties.1

private theorem pptSampler_finiteGuardTag :
    PPTSampler (fun a : ℕ × ℕ × ℕ => BeyondDS.tup [encNat a.1,encBin a.2.1,encBin a.2.2])
      (fun a => (finiteGuardTag a.2.1 a.2.2 a.1).map (fun z => encBin z.val)) :=
  finiteGuardTag_properties.1

private def garbleState (f : Str → Str) (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let args := BeyondDS.untup (fields.getD 0 [])
  let msk := BeyondDS.untup (args.getD 3 [])
  BeyondDS.tup [msk.getD 1 [],f (fields.getD 1 [])]

private theorem garbleState_poly (f : Str → Str) (hf : PolyTimeComputable f) :
    PolyTimeComputable (garbleState f) := by
  have hf' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hf
  apply stock_of_listPoly
  unfold garbleState
  dsimp only
  fun_prop

private theorem xorStr_poly : Poly (fun x : Str × Str => xorStr x.1 x.2) := by
  let β := Bool × Bool
  have hX : Poly (fun a : β => xor a.1 a.2) := ⟨PolyProgram.boolXor⟩
  have hMap : Poly (fun x : Str × Str => (x.1.zip x.2).map (fun a : β => xor a.1 a.2)) :=
    Poly.list_map (f := fun (_ : Str × Str) (v : β) => xor v.1 v.2)
      (as := fun x : Str × Str => x.1.zip x.2) (Poly.comp (f := fun a : β => xor a.1 a.2) hX Poly.snd) Poly.list_zip
  refine ⟨hMap.program.congr _ ?_⟩
  rintro ⟨l,r⟩
  exact List.map_zip_eq_zipWith

private def maskState (eval : Str → Str) (p : Str × Str) : Str :=
  let fields := BeyondDS.untup p.1
  let args := BeyondDS.untup (fields.getD 0 [])
  let msk := BeyondDS.untup (args.getD 3 [])
  let key := msk.getD 0 []
  let nonce := p.2
  let ct := fields.getD 1 []
  BeyondDS.tup [nonce,xorStr (eval (BeyondDS.tup [key,nonce])) ct]

private theorem maskState_poly (eval : Str → Str) (hEval : PolyTimeComputable eval) :
    Poly (maskState eval) := by
  have ep := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hEval
  have xp {α : Type} [Coding α] {f g : α → Str} (hf : Poly f) (hg : Poly g) :
      Poly (fun a => xorStr (f a) (g a)) := Poly.comp xorStr_poly (Poly.pair hf hg)
  unfold maskState
  dsimp only
  have hx : Poly (fun p : Str × Str =>
      xorStr (eval (BeyondDS.tup [((BeyondDS.untup
        ((BeyondDS.untup ((BeyondDS.untup p.1).getD 0 [])).getD 3 [])).getD 0 []),p.2]))
        ((BeyondDS.untup p.1).getD 1 [])) := by
    apply xp <;> fun_prop
  fun_prop

private def nonceWidth (w : Str) : Str := (BeyondDS.untup ((BeyondDS.untup w).getD 0 [])).getD 0 []

private theorem nonceWidth_poly : PolyTimeComputable nonceWidth := by
  apply stock_of_listPoly
  unfold nonceWidth
  fun_prop

theorem pptSampler_construction46SkEncFromHardwire (K : Str → RestrictedDec.Circuit)
    (hK : PolyTimeOn (id : Str → Str) (fun w => (K w).code)) (F : SEPRF) (hF : F.Efficient)
    (G : Garb) (hG : G.Efficient) (hardwire : SkEncInput → PMF Str)
    (hHardwire : PPTSampler skEncInputCode hardwire) :
    PPTSampler skEncInputCode (construction46SkEncFromHardwire K F G hardwire) := by
  let ctxCode (a : SkEncInput × Str) := BeyondDS.tup [skEncInputCode a.1,a.2]
  let msk (a : SkEncInput) := BeyondDS.untup a.2.2.2.1
  let arg (a : SkEncInput × Str) := ((msk a.1).getD 1 [],K a.2)
  let targetG (a : SkEncInput × Str) := BeyondDS.tup [(arg a).1,(arg a).2.code]
  let garble (a : SkEncInput) (w : Str) := G.circGarb ((msk a).getD 1 []) (K w)
  obtain ⟨compiler,hCompiler,hCompiled⟩ := hK
  have prep : PolyTimeOn ctxCode targetG := by
    refine ⟨garbleState compiler,garbleState_poly compiler hCompiler,?_⟩
    rintro ⟨a,w⟩
    have hw : compiler w = (K w).code := hCompiled w
    simp [garbleState,ctxCode,skEncInputCode,targetG,arg,msk,hw]
  obtain ⟨g,p,hg,hgLaw⟩ := hG.2.2.1
  have hG' : PPTSampler targetG (fun a : SkEncInput × Str => garble a.1 a.2) :=
    ⟨g,p,hg,fun a => hgLaw (arg a)⟩
  have hFirst := pptSampler_bind skEncInputCode hardwire garble hHardwire
    (pptSampler_recode ctxCode targetG _ prep hG')
  have hNonce : PPTSampler ctxCode (fun a : SkEncInput × Str => AvgPHETH.uniformDist a.1.1) := by
    apply pptSampler_uniform_of_unary
    refine ⟨nonceWidth,nonceWidth_poly,?_⟩
    rintro ⟨a,Ct⟩
    simp [nonceWidth,ctxCode,skEncInputCode]
  obtain ⟨f,hf,eqF⟩ := hF.2.1
  have hTail := pptSampler_map_code (maskState f) (maskState_poly f hf) hNonce
  let tail (a : SkEncInput) (Ct : Str) := (AvgPHETH.uniformDist a.1).map fun nonce =>
    BeyondDS.tup [nonce,xorStr (F.eval ((msk a).getD 0 []) nonce) Ct]
  have hTail' : PPTSampler ctxCode (fun a : SkEncInput × Str => tail a.1 a.2) := by
    convert hTail using 1
    funext (x : SkEncInput × Str)
    rcases x with ⟨a,Ct⟩
    apply congrArg (fun k => (AvgPHETH.uniformDist a.1).map k)
    funext nonce
    have hEq : f (BeyondDS.tup [(msk a).getD 0 [],nonce]) =
        F.eval ((msk a).getD 0 []) nonce := eqF ((msk a).getD 0 [],nonce)
    simp [maskState,msk,ctxCode,skEncInputCode] at hEq ⊢
    rw [hEq]
  have h := pptSampler_bind skEncInputCode (fun a => (hardwire a).bind (garble a)) tail hFirst hTail'
  convert h using 1
  funext a
  simp [construction46SkEncFromHardwire,garble,tail,msk,PMF.bind_bind]

private def assembleProgram (dims : Str → Str) (x : Str × Str) : Str :=
  assembleHardwiredWords x.1 (dims x.1) x.2

private theorem assembleProgram_poly (dims : Str → Str) (hD : PolyTimeComputable dims) :
    Poly (assembleProgram dims) := by
  have hd := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hD
  unfold assembleProgram assembleHardwiredWords
  dsimp only
  fun_prop

/-- When each separately sampled string encodes its intended Figure 1 field, the assembly
machine emits the exact published circuit compiler input. -/
theorem assembleHardwiredWords_eq_figCode (lam N n q m : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N*m)) (ZMod q)) (i : ℕ) (mu msk : Str)
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N*m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q) (r : List ℕ) :
    assembleHardwiredWords (skEncInputCode (lam,N,encMat q A,msk,i,mu))
      (BeyondDS.tup [encNat n,encBin q])
      (BeyondDS.tup
        [BeyondDS.tup [BeyondDS.tup [encVec q s,encVec q e],BeyondDS.tup [encMat q P,encVec q et]],
          BeyondDS.tup [encVec q tg,BeyondDS.tup (r.map encBin)]]) =
      figCode lam N n q A s e P et tg i mu r := by
  simp [assembleHardwiredWords,skEncInputCode,figCode]

/-- Combining the independent field samplers and writing the full hardwired word costs only
one polynomial tape. All fields use the original Figure 1 encodings. -/
theorem pptSampler_assembleHardwiredWords
    (n q : SkEncInput → ℕ)
    (hDims : PolyTimeOn skEncInputCode (fun a => BeyondDS.tup [encNat (n a),encBin (q a)]))
    (secret error projection smudge tags padding : SkEncInput → PMF Str)
    (hS : PPTSampler skEncInputCode secret) (hE : PPTSampler skEncInputCode error)
    (hP : PPTSampler skEncInputCode projection) (hEt : PPTSampler skEncInputCode smudge)
    (hT : PPTSampler skEncInputCode tags) (hR : PPTSampler skEncInputCode padding) :
    PPTSampler skEncInputCode (fun a =>
      (hardwireRandomWords (secret a) (error a) (projection a) (smudge a) (tags a) (padding a)).map
        (assembleHardwiredWords (skEncInputCode a) (BeyondDS.tup [encNat (n a),encBin (q a)]))) := by
  have se := pptSampler_tuple_two _ _ _ hS hE
  have pe := pptSampler_tuple_two _ _ _ hP hEt
  have tr := pptSampler_tuple_two _ _ _ hT hR
  have left := pptSampler_tuple_two _ _ _ se pe
  have all := pptSampler_tuple_two _ _ _ left tr
  obtain ⟨dim,hD,eqD⟩ := hDims
  have hMapped := pptSampler_map_code (assembleProgram dim) (assembleProgram_poly dim hD) all
  convert hMapped using 1
  funext a
  have he : dim (skEncInputCode a) = BeyondDS.tup [encNat (n a),encBin (q a)] := eqD a
  simp only [assembleProgram,he,hardwireRandomWords,pairLaw]

private theorem gaussianClockLength_poly :
    PolyTimeOn gaussianRequestCode (fun a => encNat a.2.2.2) := by
  let f : Str → Str := fun w => (BeyondDS.untup w).getD 3 []
  refine ⟨f,?_,?_⟩
  · apply stock_of_listPoly
    unfold f
    fun_prop
  · intro a; simp [f,gaussianRequestCode]

private def gaussianPost (x : Str × Str) : Str :=
  let a := BeyondDS.untup x.1
  let σ := decBin (a.getD 0 [])
  let tc := a.getD 1 []
  let rc := a.getD 2 []
  let T := (tc.take (BeyondDS.decNat tc)).length
  let r := (rc.take (BeyondDS.decNat rc)).length
  signedBits ((scalarGaussianOffset σ T r (Word.value x.2) : ℤ) - (T : ℤ))

private theorem gaussianPost_poly : Poly gaussianPost := by
  have hSigned : Poly signedBits := by
    have hs : Poly Signed.sign := ⟨PolyProgram.intSign⟩
    have ha : Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
    have hb : Poly encBin := ⟨PolyProgram.natAsList⟩
    unfold signedBits
    fun_prop
  have hCast : Poly (fun n : ℕ => (n : ℤ)) := ⟨PolyProgram.intOfNat⟩
  have hSub : Poly (fun x : ℤ × ℤ => x.1-x.2) := ⟨PolyProgram.intSub⟩
  have hOffset {α : Type} [Coding α] {sig : α → ℕ} {T r coin : α → Str}
      (hs : Poly sig) (hT : Poly T) (hr : Poly r) (hc : Poly coin) :
      Poly (fun x => scalarGaussianOffset (sig x) (T x).length (r x).length (Word.value (coin x))) :=
    Poly.comp scalarGaussianOffset_clock_poly (Poly.pair (Poly.pair hs (Poly.pair hT hr)) hc)
  unfold gaussianPost
  dsimp only
  have hp : Poly (fun p : Str × Str => scalarGaussianOffset (decBin ((BeyondDS.untup p.1).getD 0 []))
    (((BeyondDS.untup p.1).getD 1 []).take (BeyondDS.decNat ((BeyondDS.untup p.1).getD 1 []))).length
    (((BeyondDS.untup p.1).getD 2 []).take (BeyondDS.decNat ((BeyondDS.untup p.1).getD 2 []))).length
    (Word.value p.2)) := by
    apply hOffset <;> fun_prop
  fun_prop

/-- The finite Gaussian approximation is an exact single-tape polynomial-time sampler
in the same signed binary encoding used by the smudging and field-vector samplers. -/
theorem pptSampler_finiteGaussian :
    PPTSampler gaussianRequestCode (fun a => (finiteGaussian a.1 a.2.1 a.2.2.1 a.2.2.2).map signedBits) := by
  have ht := pptSampler_uniform_of_unary _ _ gaussianClockLength_poly
  have hm := pptSampler_map_code gaussianPost gaussianPost_poly ht
  convert hm using 1
  funext a
  simp only [finiteGaussian,PMF.map_comp,Function.comp_def]
  apply congrArg (fun f => (AvgPHETH.uniformDist a.2.2.2).map f)
  funext w
  have len (k : ℕ) : ((encNat k).take k).length = k := by simp [encNat]
  simp only [gaussianPost,gaussianRequestCode,BeyondDS.untup_tup_checked,List.getD_cons_zero,
    List.getD_cons_succ,decBin_encBin_checked,BeyondDS.decNat_encNat_checked,len]

private theorem signUnsigned (n : ℕ) : signedBits (n : ℤ) = false :: encBin n := by
  simp [signedBits,Signed.sign]

private theorem prefixFalse_poly : PolyTimeComputable (fun w : Str => false::w) := by
  apply stock_of_listPoly
  fun_prop

private theorem secret_ppt : PPTSampler sampleCode (fun a => (finiteSecret a).map signedBits) := by
  have h := pptSampler_map (fun w => false::w) prefixFalse_poly pptSampler_modulo
  convert h using 1
  funext a
  simp only [finiteSecret,sampleLaw,PMF.map_comp,Function.comp_def,signUnsigned]

private theorem tagInt_ppt : PPTSampler tripleCode (fun a => (tagInt a).map signedBits) := by
  have h := pptSampler_map (fun w => false::w) prefixFalse_poly pptSampler_finiteGuardTag
  change PPTSampler tripleCode _ at h
  convert h using 1
  funext a
  simp only [tagInt,PMF.map_comp,Function.comp_def,signUnsigned]

private theorem actualSecret_ppt : PPTSampler (vecCode sampleCode) (encodedResidues finiteSecret) :=
  pptSampler_iid_signed_residues _ _ secret_ppt

private theorem actualError_ppt : PPTSampler (vecCode gaussianRequestCode)
    (encodedResidues (fun a => finiteGaussian a.1 a.2.1 a.2.2.1 a.2.2.2)) :=
  pptSampler_iid_signed_residues _ _ pptSampler_finiteGaussian

private theorem actualSmudge_ppt : PPTSampler (vecCode tripleCode)
    (encodedResidues (fun a => finiteSmudging a.2.1 a.2.2 a.1)) :=
  pptSampler_iid_signed_residues _ _ pptSampler_finiteSmudging

private theorem actualTag_ppt : PPTSampler (vecCode tripleCode) (encodedResidues tagInt) :=
  pptSampler_iid_signed_residues _ _ tagInt_ppt

private theorem actualPadding_ppt : PPTSampler paddingCode
    (fun a => (iidVec (sampleLaw a.1) a.2).map fun w => BeyondDS.tup (List.ofFn w)) :=
  pptSampler_iid_tuple _ _ pptSampler_modulo

private def fieldMachine (prep : Str → Str) (i : ℕ) (w : Str) : Str := (BeyondDS.untup (prep w)).getD i []

private theorem fieldMachine_poly (prep : Str → Str) (h : PolyTimeComputable prep) (i : ℕ) :
    PolyTimeComputable (fieldMachine prep i) := by
  have hp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable h
  apply stock_of_listPoly
  unfold fieldMachine
  fun_prop

private theorem lane_sampler {ι : Type} (prep : SkEncInput → PreparedSkEnc)
    (h : PolyTimeOn skEncInputCode (fun a => (prep a).code))
    (enc : ι → Str) (law : ι → PMF Str) (get : PreparedSkEnc → ι) (i : ℕ)
    (hCode : ∀ a, (BeyondDS.untup a.code).getD i [] = enc (get a))
    (hLaw : PPTSampler enc law) :
    PPTSampler skEncInputCode (fun a => law (get (prep a))) := by
  obtain ⟨f,hf,eqF⟩ := h
  obtain ⟨M,p,hM,eqM⟩ := hLaw
  have prepPoly : PolyTimeOn skEncInputCode (fun a => enc (get (prep a))) := by
    refine ⟨fieldMachine f i, fieldMachine_poly f hf i, ?_⟩
    intro a
    have he : f (skEncInputCode a) = (prep a).code := eqF a
    simp only [fieldMachine,he,hCode]
  exact pptSampler_recode _ _ _ prepPoly ⟨M,p,hM,fun a => eqM (get (prep a))⟩

theorem pptSampler_prepared_hardwire
    (prep : SkEncInput → PreparedSkEnc) (hPrep : PolyTimeOn skEncInputCode (fun a => (prep a).code)) :
    ∃ hardwire : SkEncInput → PMF Str, PPTSampler skEncInputCode hardwire ∧
    ∀ a, hardwire a =
      preparedHardwireLaw prep a := by
  have hs := lane_sampler prep hPrep _ _ SecretInput 0 (by intro a; simp [PreparedSkEnc.code]) actualSecret_ppt
  have he := lane_sampler prep hPrep _ _ ErrorInput 1 (by intro a; simp [PreparedSkEnc.code]) actualError_ppt
  have hp := lane_sampler prep hPrep _ _ ProjectionInput 2 (by intro a; simp [PreparedSkEnc.code]) pptSampler_finiteMatrix
  have hm := lane_sampler prep hPrep _ _ SmudgeInput 3 (by intro a; simp [PreparedSkEnc.code]) actualSmudge_ppt
  have ht := lane_sampler prep hPrep _ _ TagInput 4 (by intro a; simp [PreparedSkEnc.code]) actualTag_ppt
  have hr := lane_sampler prep hPrep _ _ PaddingInput 5 (by intro a; simp [PreparedSkEnc.code]) actualPadding_ppt
  have hd : PolyTimeOn skEncInputCode (fun a => BeyondDS.tup [encNat (prep a).n,encBin (prep a).q]) := by
    obtain ⟨f,hf,eqF⟩ := hPrep
    refine ⟨fieldMachine f 6,fieldMachine_poly f hf 6,?_⟩
    intro a
    have he : f (skEncInputCode a) = (prep a).code := eqF a
    simp [fieldMachine,he,PreparedSkEnc.code]
  refine ⟨_,pptSampler_assembleHardwiredWords _ _ hd _ _ _ _ _ _ hs he hp hm ht hr,?_⟩
  intro a
  rfl

theorem pptSampler_preparedHardwireLaw (prep : SkEncInput → PreparedSkEnc)
    (h : PolyTimeOn skEncInputCode (fun a => (prep a).code)) :
    PPTSampler skEncInputCode (preparedHardwireLaw prep) := by
  obtain ⟨law,hl,he⟩ := pptSampler_prepared_hardwire prep h
  simpa only [funext he] using hl

/-- Each entry of a supported independent vector belongs to the scalar law's support. -/

private def cappedUnary (clock : Str) (n : ℕ) : Str := boundedReplicate clock n true ++ [false]
private def cappedPow2 (clock : Str) (n : ℕ) : ℕ := decBin (boundedReplicate clock n false ++ [true])

private theorem cappedUnary_exact (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    cappedUnary clock n = encNat n := by simp [cappedUnary,encNat,boundedReplicate_of_le _ _ _ h]

private theorem bitsPow2 (n : ℕ) : decBin (List.replicate n false ++ [true]) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.bit false (decBin (List.replicate n false ++ [true])) = 2^(n+1)
    rw [ih,Nat.bit_val,pow_succ,Nat.mul_comm]
    rfl

private theorem cappedPow2_exact (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    cappedPow2 clock n = 2^n := by simp [cappedPow2,boundedReplicate_of_le _ _ _ h,bitsPow2]

@[fun_prop] private theorem cappedUnary_poly : Poly (fun x : Str × ℕ => cappedUnary x.1 x.2) := by
  unfold cappedUnary
  have p : Poly (fun v : Str × ℕ => boundedReplicate v.1 v.2 true) :=
    Poly.comp (f := fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2)
      (g := fun v : Str × ℕ => (v.1,v.2,true))
      poly_boundedReplicate (Poly.pair Poly.fst (Poly.pair Poly.snd
        (OAI.MetricKMedian.Binary.Automatic.Poly.const true)))
  fun_prop

@[fun_prop] private theorem cappedPow2_poly : Poly (fun x : Str × ℕ => cappedPow2 x.1 x.2) := by
  unfold cappedPow2
  have p : Poly (fun v : Str × ℕ => boundedReplicate v.1 v.2 false) :=
    Poly.comp (f := fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2)
      (g := fun v : Str × ℕ => (v.1,v.2,false))
      poly_boundedReplicate (Poly.pair Poly.fst (Poly.pair Poly.snd
        (OAI.MetricKMedian.Binary.Automatic.Poly.const false)))
  fun_prop

private def wires (lam q n m d chi chit B T r tickets padding rawCount : Str) : Str :=
  BeyondDS.tup [
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,q],n],q],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [chi,T,r,tickets],d],q],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,q],lam],n],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,m,chit],lam],q],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,q,B],lam],q],
    BeyondDS.tup [BeyondDS.tup [lam,padding],rawCount],
    BeyondDS.tup [n,q]]

private def prepare (fN fQ fChi fChit fB clock : Str → Str) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let wlam := fs.getD 0 []
  let wN := fs.getD 1 []
  let raw := BeyondDS.tup [wlam,wN]
  let lam := BeyondDS.decNat wlam
  let N := decBin wN
  let qCode := fQ raw
  let q := decBin qCode
  let n := if N = 0 then 0 else decBin (fN raw)
  let chi := if N = 0 then 0 else decBin (fChi raw)
  let k := Nat.clog 2 q
  let m := n*k
  let d := Nat.clog 2 N*m
  let T := countCutoff lam chi
  let r := countPrecision lam T
  let c := clock w
  wires wlam qCode (cappedUnary c n) (encBin m) (cappedUnary c d) (encBin chi) (fChit raw) (fB raw)
    (cappedUnary c T) (cappedUnary c r) (cappedUnary c (countTickets lam r))
    (encBin (cappedPow2 c (k+lam)/q)) (cappedUnary c (d+n*lam+lam))

private theorem prepare_poly (fN fQ fChi fChit fB clock : Str → Str)
    (hN : PolyTimeComputable fN) (hQ : PolyTimeComputable fQ)
    (hChi : PolyTimeComputable fChi) (hChit : PolyTimeComputable fChit)
    (hB : PolyTimeComputable fB) (hClock : PolyTimeComputable clock) :
    PolyTimeComputable (prepare fN fQ fChi fChit fB clock) := by
  have hN' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hN
  have hQ' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hQ
  have hChi' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hChi
  have hChit' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hChit
  have hB' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hB
  have hClock' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hClock
  have hb : Poly encBin := ⟨PolyProgram.natAsList⟩
  apply stock_of_listPoly
  unfold prepare wires countCutoff countPrecision countTickets
  simp only [pow_two]
  fun_prop

private theorem all_counts_le (z lam n chi k lgN : ℕ) (hZ : 2 ≤ z)
    (hLam : lam ≤ z) (hn : n ≤ z) (hchi : chi ≤ z) (hk : k ≤ z) (hN : lgN ≤ z) :
    let d := lgN*(n*k)
    let T := countCutoff lam chi
    let r := countPrecision lam T
    n ≤ z^12 ∧ d ≤ z^12 ∧ T ≤ z^12 ∧ r ≤ z^12 ∧ countTickets lam r ≤ z^12 ∧
      k+lam ≤ z^12 ∧ d+n*lam+lam ≤ z^12 := by
  have grow {j k : ℕ} (h : j ≤ k) : z^j ≤ z^k := Nat.pow_le_pow_right (by omega) h
  have h1 {j : ℕ} (h : 1 ≤ j) : z ≤ z^j := by simpa only [pow_one] using grow h
  have h2 {j : ℕ} (h : 2 ≤ j) : 2 ≤ z^j := hZ.trans (h1 (by omega))
  have h3 : 3 ≤ z^2 := by nlinarith
  have h12 : 12 ≤ z^4 := by
    have h := Nat.pow_le_pow_left hZ 4
    exact (by decide : 12 ≤ 2^4).trans h
  have d : lgN*(n*k) ≤ z^3 := (Nat.mul_le_mul hN (Nat.mul_le_mul hn hk)).trans_eq (by ring)
  have t : countCutoff lam chi ≤ z^5 := by
    unfold countCutoff
    have hChi := Nat.pow_le_pow_left hchi 2
    have h := hChi.trans (grow (by decide : 2 ≤ 3))
    have hL := hLam.trans (h1 (by decide : 1 ≤ 3))
    calc
      _ ≤ 3*z^3 := by omega
      _ ≤ z^2*z^3 := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  have r : countPrecision lam (countCutoff lam chi) ≤ z^9 := by
    unfold countPrecision
    have hL := hLam.trans (h1 (by decide : 1 ≤ 5))
    have hP : 1 ≤ z^5 := by have := h2 (by decide : 2 ≤ 5); omega
    calc
      _ ≤ 12*z^5 := by omega
      _ ≤ z^4*z^5 := Nat.mul_le_mul_right _ h12
      _ = _ := by ring
  have b : countTickets lam (countPrecision lam (countCutoff lam chi)) ≤ z^11 := by
    unfold countTickets
    have hL := hLam.trans (h1 (by decide : 1 ≤ 9))
    calc
      _ ≤ 3*z^9 := by omega
      _ ≤ z^2*z^9 := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  have hkl : k+lam ≤ z^2 := by nlinarith
  have hraw : lgN*(n*k)+n*lam+lam ≤ z^5 := by
    have hP : n*lam ≤ z^3 := (Nat.mul_le_mul hn hLam).trans ((by rw [← pow_two]; exact grow (by decide)) : z*z ≤ z^3)
    have hL := hLam.trans (h1 (by decide : 1 ≤ 3))
    calc
      _ ≤ 3*z^3 := by omega
      _ ≤ z^2*z^3 := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  exact ⟨hn.trans (h1 (by decide)),d.trans (grow (by decide)),t.trans (grow (by decide)),
    r.trans (grow (by decide)),b.trans (grow (by decide)),hkl.trans (grow (by decide)),hraw.trans (grow (by decide))⟩

/-- Every numeric sampler parameter of the explicit finite skEnc can be assembled in
polynomial time directly from the mission's original secret-encryption argument code. -/
theorem sourcePreparedSkEnc_poly (P : Params) (c : ℕ) (hP : P.Valid c) :
    PolyTimeOn skEncInputCode (fun a => (sourcePreparedSkEnc P a).code) := by
  have hN : PolyTimeOn rawParams (fun a => encBin (P.n a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hQ : PolyTimeOn rawParams (fun a => encBin (P.q a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hChi : PolyTimeOn rawParams (fun a => encBin (P.chi a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hChit : PolyTimeOn rawParams (fun a => encBin (P.chit a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hB : PolyTimeOn rawParams (fun a => encBin (P.B a.1 a.2)) := hP.2.2.1 _ (by simp)
  obtain ⟨degree,hNSize⟩ := hP.2.1
  let base (a : ℕ × ℕ) := (rawParams a).length+2
  obtain ⟨cQ,hcQ⟩ := hQ.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun _ => by dsimp [base]; omega) (fun _ => by simp [base])
  obtain ⟨fN,hfN,eqN⟩ := hN
  obtain ⟨fQ,hfQ,eqQ⟩ := hQ
  obtain ⟨fChi,hfChi,eqChi⟩ := hChi
  obtain ⟨fChit,hfChit,eqChit⟩ := hChit
  obtain ⟨fB,hfB,eqB⟩ := hB
  let e := 1+degree+cQ+(degree+2)*degree
  let clock (w : Str) := encNat ((w.length+2)^(e*12))
  refine ⟨prepare fN fQ fChi fChit fB clock,prepare_poly _ _ _ _ _ _ hfN hfQ hfChi hfChit hfB
    (polyTimeComputable_encNat_padded_length_pow (e*12)),?_⟩
  rintro ⟨lam,N,crs,msk,i,mu⟩
  let a : SkEncInput := (lam,N,crs,msk,i,mu)
  let x := skEncInputCode a
  let t := base (lam,N)
  let z := t^e
  have ht : 2 ≤ t := by dsimp [t,base]; omega
  have htz : t ≤ z := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (by dsimp [e]; omega : 1 ≤ e)
  have htL : lam+Nat.clog 2 N+2 ≤ t := by
    have h : Nat.clog 2 N ≤ (encBin N).length := by simpa using clog_decBin_le_length (encBin N)
    simp only [t,base,rawParams,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,encNat,List.length_append,List.length_replicate]
    omega
  have hX : t ≤ x.length+2 := by
    simp only [t,base,rawParams,x,a,skEncInputCode,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  let n := if N=0 then 0 else P.n lam N
  let chi := if N=0 then 0 else P.chi lam N
  have hnb : n ≤ t^degree := by
    dsimp only [n]
    split
    · exact Nat.zero_le _
    · apply (hNSize _ _ (by omega)).1.trans
      exact Nat.pow_le_pow_left htL _
  have hchi : chi ≤ z := by
    dsimp only [chi]
    split
    · exact Nat.zero_le _
    · have hNPos : 1 ≤ N := by omega
      have hn' : P.n lam N ≤ t^degree := (hNSize _ _ hNPos).1.trans (Nat.pow_le_pow_left htL _)
      have hn2 : P.n lam N+2 ≤ t^(degree+2) := by
        have ho : 1 ≤ t^degree := Nat.one_le_pow _ _ (by omega)
        have ht2 : 3 ≤ t^2 := by nlinarith
        calc
          _ ≤ 3*t^degree := by omega
          _ ≤ t^2*t^degree := Nat.mul_le_mul_right _ ht2
          _ = _ := by ring
      calc
        _ ≤ (P.n lam N+2)^degree := (hNSize _ _ hNPos).2
        _ ≤ (t^(degree+2))^degree := Nat.pow_le_pow_left hn2 _
        _ ≤ z := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)
  have hq : Nat.clog 2 (P.q lam N) ≤ z := by
    have hp : Nat.clog 2 (P.q lam N) ≤ (encBin (P.q lam N)).length := by
      simpa using clog_decBin_le_length (encBin (P.q lam N))
    exact (hp.trans (hcQ (lam,N))).trans (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
  have hn : n ≤ z := hnb.trans (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
  have hzC : z^12 ≤ (clock x).length := by
    have h : (t^e)^12 ≤ (x.length+2)^(e*12) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_left hX _
    have hl : (clock x).length = (x.length+2)^(e*12)+1 := by simp [clock,encNat]
    rw [hl]
    exact h.trans (Nat.le_succ _)
  obtain ⟨hnC,hdC,hTC,hrC,hbC,hkc,hraw⟩ := all_counts_le z lam n chi
    (Nat.clog 2 (P.q lam N)) (Nat.clog 2 N) (by omega) (by omega) hn hchi hq (by omega)
  have eN : fN (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.n lam N) := eqN (lam,N)
  have eQ : fQ (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.q lam N) := eqQ (lam,N)
  have eChi : fChi (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.chi lam N) := eqChi (lam,N)
  have eChit : fChit (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.chit lam N) := eqChit (lam,N)
  have eB : fB (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.B lam N) := eqB (lam,N)
  change prepare fN fQ fChi fChit fB clock x = (sourcePreparedSkEnc P a).code
  simp only [prepare,show BeyondDS.untup x = [encNat lam,encBin N,crs,msk,encBin i,mu] by simp [x,a,skEncInputCode],
    List.getD_cons_zero,List.getD_cons_succ,BeyondDS.decNat_encNat_checked,decBin_encBin_checked,
    eN,eQ,eChi,eChit,eB]
  rw [cappedUnary_exact _ _ (hnC.trans hzC),cappedUnary_exact _ _ (hdC.trans hzC),
    cappedUnary_exact _ _ (hTC.trans hzC),cappedUnary_exact _ _ (hrC.trans hzC),
    cappedUnary_exact _ _ (hbC.trans hzC),cappedPow2_exact _ _ (hkc.trans hzC),
    cappedUnary_exact _ _ (hraw.trans hzC)]
  rfl

theorem pptSampler_construction46FiniteSkEnc (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (F : SEPRF) (hF : F.Efficient) (G : Garb) (hG : G.Efficient) :
    PPTSampler skEncInputCode (construction46FiniteSkEnc P K F G) := by
  exact pptSampler_construction46SkEncFromHardwire K hK.1 F hF G hG _
    (pptSampler_preparedHardwireLaw _ (sourcePreparedSkEnc_poly P c hP))
end PPSLattice.FiniteCoins

open PPSLattice PPSLattice.FiniteCoins
theorem solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (F : SEPRF) (hF : F.Efficient) (G : Garb) (hG : G.Efficient) :
    PPTSampler skEncInputCode (construction46FiniteSkEnc P K F G) := by
  exact pptSampler_construction46FiniteSkEnc P c hP K sC hK F hF G hG
