-- Prove2me | solution 1 for PPSLattice.FiniteCoins.totalFiniteConstruction46_properties
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:04:58.166061+00:00
-- url     : https://prove2.me/submissions/4d9d5818-df39-4d6e-bd42-90bf0f323d75

import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Theorems.hex_2f.hex_b8.Thm_ShiTM_exists_stepAux_stack_growth_bound
import Theorems.hex_ed.hex_2e.Thm_ShiTM_outputLength_le_of_outputsInTime
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_e6.hex_e7.Def_PPSLattice_TotalFiniteConstruction46
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_25.hex_85.Def_PPSLattice_HomEval_Efficient
import Definitions.hex_a0.hex_77.Def_PPSLattice_SEPRF_Efficient
import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Definitions.hex_f6.hex_7c.Def_RestrictedDec_encOpt
import Definitions.hex_40.hex_84.Def_PPSLattice_PPS_FullyCompact
import Definitions.hex_40.hex_b3.Def_PPSLattice_RawCipherRecode
import Theorems.hex_92.hex_c6.Thm_PPSLattice_FiniteCoins_pptSampler_construction46FiniteGSetup
import Theorems.hex_10.hex_03.Thm_PPSLattice_FiniteCoins_sourcePreparedSkEnc_poly
import Theorems.hex_f6.hex_13.Thm_PPSLattice_FiniteCoins_membershipCircuitCode_polyTimeOn
import Theorems.hex_52.hex_ef.Thm_PPSLattice_FiniteCoins_pptSampler_construction46FiniteSkEnc
import Theorems.hex_32.hex_b2.Thm_PPSLattice_FiniteCoins_finiteConstruction46_correct
import Theorems.hex_ce.hex_1e.Thm_PPSLattice_FiniteCoins_construction46_garbled_length_poly_positive
import Theorems.hex_57.hex_cd.Thm_PPSLattice_FiniteCoins_rawCipherRecode_properties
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

namespace BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS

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

namespace Turing.TM2ComputableInPolyTime

/-- A polynomial-time machine's encoded output length has a uniform polynomial bound in
the length of its encoded input. This allows arbitrary encodings and input/output types. -/
private theorem finiteScheme_encodedOutputLength_le_polynomial
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2ComputableInPolyTime ea eb f) :
    ∃ p : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ p.eval (ea a).length := by
  let _ : Fintype M.tm.K := M.tm.kFin
  let _ : Fintype M.tm.Λ := M.tm.ΛFin
  obtain ⟨c, hc⟩ := ShiTM.exists_stepAux_stack_growth_bound M.tm.m
  refine ⟨Polynomial.X + Polynomial.C c * M.time, ?_⟩
  intro a
  simpa only [List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C_mul] using
    ShiTM.outputLength_le_of_outputsInTime c hc _ _ _ (M.outputsFun a)

end Turing.TM2ComputableInPolyTime


open Polynomial
namespace PPSLattice
/-- All output strings in an exact finite-coin sampler's support have polynomially bounded length. -/
theorem PPTSampler.outputLength_le_polynomial {ι : Type} {code : ι → Str} {law : ι → PMF Str}
    (h : PPTSampler code law) :
    ∃ p : ℕ[X], ∀ a, ∀ w ∈ (law a).support, w.length ≤ p.eval (code a).length := by
  obtain ⟨_, p, ⟨M⟩, he⟩ := h
  obtain ⟨q, hq⟩ := Turing.TM2ComputableInPolyTime.finiteScheme_encodedOutputLength_le_polynomial M
  refine ⟨q.comp (2 * (X + p + 2)), ?_⟩
  intro a w hw
  rw [he] at hw
  obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  simpa only [id_eq, BeyondDS.tup_length_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, List.length_ofFn, add_zero, zero_add, Nat.reduceAdd, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] using
    hq (BeyondDS.tup [code a, List.ofFn c])
end PPSLattice

namespace FinitePPSSize
/-- Compose a natural-coefficient polynomial bound with a power bound for the input size.
The lower bound on the base absorbs all fixed coefficients into one exponent. -/
theorem uniformPowBound_of_polynomial {ι : Type*}
    (p : Polynomial ℕ) (inputSize outputSize base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a)
    (hinput : ∀ a, inputSize a ≤ base a ^ d)
    (houtput : ∀ a, outputSize a ≤ p.eval (inputSize a)) :
    ∃ c : ℕ, ∀ a, outputSize a ≤ base a ^ c := by
  classical
  refine ⟨p.eval 1 + d*p.natDegree, ?_⟩
  intro a
  have hcap (i : ℕ) (hi : i ∈ Finset.range (p.natDegree+1)) :
      inputSize a ^ i ≤ base a ^ (d*p.natDegree) := by
    calc
      _ ≤ (base a ^ d)^i := Nat.pow_le_pow_left (hinput a) i
      _ ≤ (base a ^ d)^p.natDegree :=
        Nat.pow_le_pow_right (Nat.pow_pos ((by decide : 0 < 2).trans_le (hbase a)))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := (pow_mul (base a) d p.natDegree).symm
  have hsum : (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have hcoeff : p.eval 1 ≤ base a ^ p.eval 1 :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hbase a) _)
  calc
    outputSize a ≤ p.eval (inputSize a) := houtput a
    _ = ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * inputSize a ^ i :=
      Polynomial.eval_eq_sum_range _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * base a ^ (d*p.natDegree) :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hcap i hi)
    _ = p.eval 1 * base a ^ (d*p.natDegree) := by rw [←Finset.sum_mul,hsum]
    _ ≤ base a ^ p.eval 1 * base a ^ (d*p.natDegree) := Nat.mul_le_mul_right _ hcoeff
    _ = _ := (pow_add _ _ _).symm
end FinitePPSSize

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice

/-- Positive input and output widths force positive garbling width. Two
zero-gate circuits differing in a projection cannot both garble to []. -/
theorem blindGarb_glen_pos (G : Garb) (hG : G.IsBlindGarb)
    {lam s ell lo : ℕ} (hl : 1 ≤ lam) (hs : 1 ≤ s) (he : 1 ≤ ell) (ho : 1 ≤ lo) :
    1 ≤ G.glen lam s ell lo := by
  obtain ⟨gk,hk⟩ := (G.setup lam s ell).support_nonempty
  let cTrue : RestrictedDec.Circuit := ⟨[],List.replicate lo 0⟩
  let cFalse : RestrictedDec.Circuit := ⟨[],List.replicate lo ell⟩
  let x : Str := List.replicate ell true
  have hx : x.length = ell := List.length_replicate
  have hCT : circSize cTrue ≤ s := Nat.zero_le _
  have hCF : circSize cFalse ≤ s := Nat.zero_le _
  obtain ⟨t,ht⟩ := (G.circGarb gk cTrue).support_nonempty
  obtain ⟨f,hf⟩ := (G.circGarb gk cFalse).support_nonempty
  have hLT := hG.1 lam s ell hl hs he gk hk cTrue hCT t ht
  have hLF := hG.1 lam s ell hl hs he gk hk cFalse hCF f hf
  have hET := hG.2.1 lam s ell hl hs he gk hk cTrue hCT x hx t ht
  have hEF := hG.2.1 lam s ell hl hs he gk hk cFalse hCF x hx f hf
  have hFirst : (List.replicate ell true).getD 0 false = true :=
    List.getD_replicate true (by omega : 0 < ell)
  have hTrue : cTrue.eval x = List.replicate lo true := by
    simp only [cTrue, x, RestrictedDec.Circuit.eval, List.foldl_nil,List.map_replicate,hFirst]
  have hFalse : cFalse.eval x = List.replicate lo false := by
    simp [cFalse, x, RestrictedDec.Circuit.eval]
  by_contra! hz
  have hz' : G.glen lam s ell lo = 0 := by omega
  have ht' : t = [] := List.length_eq_zero_iff.mp (by simpa [cTrue,hz'] using hLT)
  have hf' : f = [] := List.length_eq_zero_iff.mp (by simpa [cFalse,hz'] using hLF)
  rw [ht', hTrue] at hET
  rw [hf', hFalse] at hEF
  have : (List.replicate lo true).headD false = (List.replicate lo false).headD false :=
    congrArg (fun a : Str => a.headD false) (hET.symm.trans hEF)
  cases lo with
  | zero => omega
  | succ n => simp [List.replicate_succ] at this

/-- A correct Figure 1 compiler allocates at least one gate at positive
security parameter: with all-zero inputs a chosen payload can require true. -/
theorem figCompilerValid_size_pos (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (lam N n q : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N) (hq : q.Prime) :
    1 ≤ sC lam N n q := by
  let m := n * Nat.clog 2 q
  let a := Nat.clog 2 N * m
  let ell := n * m * Nat.clog 2 q
  let A : Matrix (Fin n) (Fin a) (ZMod q) := 0
  let s : Fin n → ZMod q := 0
  let e : Fin a → ZMod q := 0
  let P : Matrix (Fin n) (Fin lam) (ZMod q) := 0
  let et : Fin lam → ZMod q := 0
  let tg : Fin lam → ZMod q := 0
  let mu : Str := List.replicate lam true
  let r : List ℕ := List.replicate (a+n*lam+lam) 0
  let x : Str := List.replicate ell false
  have hp : 0 < 2 ^ (Nat.clog 2 q + lam) / q := by
    apply Nat.div_pos _ hq.pos
    exact (Nat.le_pow_clog (by decide) q).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hr : ∀ v ∈ r, v < 2 ^ (Nat.clog 2 q + lam) / q := by
    intro v hv
    have he := List.eq_of_mem_replicate hv
    simpa only [he] using hp
  have hi : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,hN⟩
  obtain ⟨hSize,hEval⟩ := hK.2.2 lam N n q hq A s e P et tg 1 mu r hi
    (by simp [mu]) (by simp [r,a,m]) hr
  have hE := hEval x (by simp [x,ell,m])
  let C := K (figCode lam N n q A s e P et tg 1 mu r)
  change C.eval x = _ at hE
  have hTail : true ∈ figOut q n m N lam A s e P et tg 1 mu r x := by
    rw [figOut_eq_pre_append_dynamic, List.mem_append]
    right
    unfold figDynamicOut
    rw [List.mem_append]
    right
    rw [List.mem_ofFn]
    refine ⟨⟨0,by omega⟩, ?_⟩
    have hDiv : q / (2*q) = 0 := Nat.div_eq_of_lt (by have := hq.pos; omega)
    unfold round2
    simp [tg, mu, Nat.zero_lt_of_lt hl,hDiv]
  by_contra! hZ
  have hEmpty : C.gates = [] := List.length_eq_zero_iff.mp (by
    change C.gates.length ≤ sC lam N n q at hSize
    omega)
  rw [← hE, RestrictedDec.Circuit.eval, hEmpty] at hTail
  simp [x] at hTail

/-- The challenge width used by the SEPRF reductions is positive for every
admissible population under the exact compiler and garbling interfaces. -/
theorem construction46_garbled_width_pos (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (hG : G.IsBlindGarb) (lam N : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N) :
    1 ≤ c46L P sC G lam N := by
  obtain ⟨hQ,hNum,_⟩ := hP.1 lam N hN
  have hLog : 0 < Nat.clog 2 (P.q lam N) := Nat.clog_pos (by decide) hQ.one_lt
  have hM : 0 < P.m lam N := Nat.mul_pos (by omega) hLog
  have hEll : 1 ≤ c46InLen P lam N := by
    unfold c46InLen
    have h := Nat.mul_pos (Nat.mul_pos (by omega : 0 < P.n lam N) hM) hLog
    omega
  have hOut : 1 ≤ c46OutLen P lam N := by unfold c46OutLen; omega
  unfold c46L
  exact blindGarb_glen_pos G hG hl
    (figCompilerValid_size_pos K sC hK lam N (P.n lam N) (P.q lam N) hl hN hQ)
    hEll hOut

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace PPSLattice.FiniteCoins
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

/-- Read a fixed-width field at a binary offset and reduce it to its canonical residue. -/
def residueAt (q wd : ℕ) (w : Str) (j : ℕ) := decBin ((w.drop (j*wd)).take wd) % q

@[fun_prop] theorem residueAt_poly : Poly (fun x : ℕ × ℕ × Str × ℕ =>
    residueAt x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold residueAt
  fun_prop

theorem residueAt_eq (q wd k : ℕ) (w : Str) (j : Fin k) :
    residueAt q wd w j.val = (decVec q wd k w j).val := by
  simp [residueAt,decVec,ZMod.val_natCast]

private def normalizeRow (clock : Str) (q rowsCols : ℕ) (w : Str) (row : ℕ) : Str :=
  let wd := Nat.clog 2 q
  (boundedRange clock rowsCols).flatMap fun col =>
    boundedFixedBits clock wd (residueAt q wd w (row*rowsCols+col))

private theorem normalizeRow_poly :
    Poly (fun x : Str × ℕ × ℕ × Str × ℕ => normalizeRow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold normalizeRow
  dsimp only
  fun_prop

/-- Parse and re-encode a source matrix. All loops and fixed-width outputs use a
word-length allowance, so malformed parameters also yield a total polynomial machine. -/
def normalizeMatrix (clock : Str) (q n cols : ℕ) (w : Str) : Str :=
  (boundedRange clock n).flatMap (normalizeRow clock q cols w)

theorem normalizeMatrix_poly :
    Poly (fun x : Str × ℕ × ℕ × ℕ × Str => normalizeMatrix x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold normalizeMatrix
  have h : Poly (fun x : (Str × ℕ × ℕ × ℕ × Str) × ℕ =>
      normalizeRow x.1.1 x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) :=
    Poly.comp (g := fun x : (Str × ℕ × ℕ × ℕ × Str) × ℕ =>
      (x.1.1,x.1.2.1,x.1.2.2.2.1,x.1.2.2.2.2,x.2)) normalizeRow_poly (by fun_prop)
  fun_prop

theorem normalizeMatrix_eq (clock : Str) (q n cols : ℕ) (w : Str)
    (hn : n ≤ clock.length) (hc : cols ≤ clock.length) (hq : Nat.clog 2 q ≤ clock.length) :
    normalizeMatrix clock q n cols w = encMat q (decMat q n cols w) := by
  have hRange (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp
  simp only [normalizeMatrix,boundedRange_of_le _ _ hn,encMat,encVec,decMat,Matrix.of_apply,
    List.ofFn_eq_map, List.flatMap_def]
  rw [← hRange n,List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_def,normalizeRow,boundedRange_of_le _ _ hc,List.flatMap_def]
  rw [← hRange cols,List.map_map]
  congr 1
  apply List.map_congr_left
  intro col _
  simp only [Function.comp_def,boundedFixedBits_of_le _ _ _ hq,residueAt,decVec,ZMod.val_natCast]
  have hIdx : (finProdFinEquiv (row,col)).val = row.val*cols+col.val := by
    change col.val+cols*row.val = _
    ac_rfl
  rw [hIdx]

end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins
/-- The security and population inputs on the positive domain of the PPS construction. -/
structure C46Input where
  lam : ℕ
  N : ℕ
  hLam : 1 ≤ lam
  hN : 1 ≤ N

def C46Input.code (a : C46Input) : Str := BeyondDS.tup [encNat a.lam,encBin a.N]

private theorem widths_le_power (z lam lgN n lgq : ℕ) (hz : 2 ≤ z)
    (hl : lam ≤ z) (hN : lgN ≤ z) (hn : n ≤ z) (hq : lgq ≤ z) :
    n*(n*lgq)*lgq ≤ z^4 ∧
      (lgN*(n*lgq)+n*lam+lam)*(lgq+lam)+lam ≤ z^8 := by
  constructor
  · calc
      _ ≤ z*(z*z)*z := Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.mul_le_mul hn hq)) hq
      _ = z^4 := by ring
  · have zle (i : ℕ) (hi : 1 ≤ i) : z ≤ z^i := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < z) hi
    have hqL : lgq+lam ≤ z^2 := by
      calc
        _ ≤ 2*z := by omega
        _ ≤ z*z := Nat.mul_le_mul_right _ hz
        _ = _ := by ring
    have hd : lgN*(n*lgq)+n*lam+lam ≤ z^5 := by
      have hz2 : 3 ≤ z^2 := by nlinarith
      have hTriple := Nat.mul_le_mul hN (Nat.mul_le_mul hn hq)
      have hPair := Nat.mul_le_mul hn hl
      have hp : z^2 ≤ z^3 := Nat.pow_le_pow_right (by omega) (by decide)
      calc
        _ ≤ z^3+z^3+z^3 := by
          have hTriple' : lgN*(n*lgq) ≤ z^3 := hTriple.trans_eq (by ring)
          have hPair' : n*lam ≤ z^3 := hPair.trans (by rw [pow_two] at hp; exact hp)
          exact Nat.add_le_add (Nat.add_le_add hTriple' hPair') (hl.trans (zle 3 (by decide)))
        _ = 3*z^3 := by ring
        _ ≤ z^2*z^3 := Nat.mul_le_mul_right _ hz2
        _ = _ := by ring
    calc
      _ ≤ z^5*z^2+z := Nat.add_le_add (Nat.mul_le_mul hd hqL) hl
      _ = z^7+z := by ring
      _ ≤ z^7+z^7 := Nat.add_le_add_left (zle 7 (by decide)) _
      _ = 2*z^7 := by ring
      _ ≤ z*z^7 := Nat.mul_le_mul_right _ hz
      _ = _ := by ring

private def unaryBounded (clock : Str) (n : ℕ) : Str := boundedReplicate clock n true ++ [false]

@[fun_prop] private theorem unaryBounded_poly : Poly (fun x : Str × ℕ => unaryBounded x.1 x.2) := by
  unfold unaryBounded
  have p : Poly (fun v : Str × ℕ => boundedReplicate v.1 v.2 true) :=
    Poly.comp (f := fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2)
      (g := fun v : Str × ℕ => (v.1,v.2,true))
      poly_boundedReplicate (Poly.pair Poly.fst (Poly.pair Poly.snd
        (OAI.MetricKMedian.Binary.Automatic.Poly.const true)))
  fun_prop

@[simp] private theorem unaryBounded_eq (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    unaryBounded clock n = encNat n := by simp [unaryBounded,encNat,boundedReplicate_of_le _ _ _ h]

private def measureDims (fN fQ fSize clock : Str → Str) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let lam := fs.getD 0 []
  let lamNum := BeyondDS.decNat lam
  let N := fs.getD 1 []
  let lgN := Nat.clog 2 (decBin N)
  let n := decBin (fN w)
  let q := fQ w
  let lgq := Nat.clog 2 (decBin q)
  let m := n*lgq
  let c := clock w
  let inLen := n*m*lgq
  let outLen := (lgN*m+n*lamNum+lamNum)*(lgq+lamNum)+lamNum
  let s := fSize (BeyondDS.tup [lam,N,unaryBounded c n,q])
  BeyondDS.tup [lam,s,unaryBounded c inLen,unaryBounded c outLen]

private theorem measureDims_poly (fN fQ fSize clock : Str → Str)
    (hN : PolyTimeComputable fN) (hQ : PolyTimeComputable fQ)
    (hSize : PolyTimeComputable fSize) (hClock : PolyTimeComputable clock) :
    PolyTimeComputable (measureDims fN fQ fSize clock) := by
  have hN' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hN
  have hQ' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hQ
  have hS' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hSize
  have hC' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hClock
  apply stock_of_listPoly
  unfold measureDims
  dsimp only
  fun_prop

theorem construction46_dimension_codes_poly (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC) :
    PolyTimeOn C46Input.code (fun a => BeyondDS.tup [encNat a.lam,
      encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N)),
      encNat (c46InLen P a.lam a.N),encNat (c46OutLen P a.lam a.N)]) := by
  let pairCode (a : ℕ × ℕ) := BeyondDS.tup [encNat a.1,encBin a.2]
  have hN : PolyTimeOn pairCode (fun a => encBin (P.n a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hQ : PolyTimeOn pairCode (fun a => encBin (P.q a.1 a.2)) := hP.2.2.1 _ (by simp)
  obtain ⟨degree,hSize⟩ := hP.2.1
  let base (a : ℕ × ℕ) := (pairCode a).length+2
  obtain ⟨dQ,hDQ⟩ := hQ.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun _ => by dsimp [base]; omega) (fun _ => by simp [base])
  obtain ⟨fN,hfN,eqN⟩ := hN
  obtain ⟨fQ,hfQ,eqQ⟩ := hQ
  obtain ⟨fS,hfS,eqS⟩ := hK.2.1
  let e := 1+degree+dQ
  let clock (w : Str) := encNat ((w.length+2)^(e*8))
  refine ⟨measureDims fN fQ fS clock,measureDims_poly _ _ _ _ hfN hfQ hfS
    (polyTimeComputable_encNat_padded_length_pow _),?_⟩
  intro a
  let x := a.code
  let z := (base (a.lam,a.N))^e
  have hz0 : 2 ≤ base (a.lam,a.N) := by dsimp [base]; omega
  have hz : base (a.lam,a.N) ≤ z := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < base (a.lam,a.N))
      (by dsimp [e]; omega : 1 ≤ e)
  have hLenN : Nat.clog 2 a.N ≤ (encBin a.N).length := by
    simpa using clog_decBin_le_length (encBin a.N)
  have hBaseSize : a.lam + Nat.clog 2 a.N + 2 ≤ base (a.lam,a.N) := by
    simp only [base,pairCode,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,encNat,List.length_append,List.length_replicate]
    omega
  have hn : P.n a.lam a.N ≤ z := by
    calc
      _ ≤ (a.lam+Nat.clog 2 a.N+2)^degree := (hSize _ _ a.hN).1
      _ ≤ (base (a.lam,a.N))^degree := Nat.pow_le_pow_left hBaseSize _
      _ ≤ z := Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)
  have hq : Nat.clog 2 (P.q a.lam a.N) ≤ z := by
    have h : Nat.clog 2 (P.q a.lam a.N) ≤ (encBin (P.q a.lam a.N)).length := by
      simpa using clog_decBin_le_length (encBin (P.q a.lam a.N))
    exact (h.trans (hDQ (a.lam,a.N))).trans (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
  obtain ⟨hIn,hOut⟩ := widths_le_power z a.lam (Nat.clog 2 a.N) (P.n a.lam a.N)
    (Nat.clog 2 (P.q a.lam a.N)) (by omega) (by omega) (by omega) hn hq
  have hClock : z^8 ≤ (clock x).length := by
    simp [clock,encNat,x,z,base,pairCode,C46Input.code,pow_mul]
  have hz8 : z ≤ z^8 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < z) (by decide : 1 ≤ 8)
  have h4 : z^4 ≤ z^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn' : P.n a.lam a.N ≤ (clock x).length := hn.trans (hz8.trans hClock)
  have hi' : c46InLen P a.lam a.N ≤ (clock x).length := hIn.trans (h4.trans hClock)
  have ho' : c46OutLen P a.lam a.N ≤ (clock x).length := hOut.trans hClock
  have eqN' : fN a.code = encBin (P.n a.lam a.N) := eqN (a.lam,a.N)
  have eqQ' : fQ a.code = encBin (P.q a.lam a.N) := eqQ (a.lam,a.N)
  have hNUnary := unaryBounded_eq _ _ hn'
  have hIUnary := unaryBounded_eq _ _ hi'
  have hOUnary := unaryBounded_eq _ _ ho'
  simp only [x,c46InLen,c46OutLen,Params.m] at hNUnary hIUnary hOUnary
  have eqS' : fS (BeyondDS.tup [encNat a.lam,encBin a.N,encNat (P.n a.lam a.N),encBin (P.q a.lam a.N)]) =
      encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N)) :=
    eqS (a.lam,a.N,P.n a.lam a.N,P.q a.lam a.N)
  simp only [measureDims,show BeyondDS.untup a.code = [encNat a.lam,encBin a.N] by simp [C46Input.code],
    List.getD_cons_zero,List.getD_cons_succ,BeyondDS.decNat_encNat_checked,decBin_encBin_checked,
    eqN',eqQ',hNUnary,hIUnary,hOUnary,eqS',c46InLen,c46OutLen,Params.m]

theorem composeConstruction {f g : Str → Str} (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (fun w => f (g w)) :=
  stock_of_listPoly (Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hf)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hg))

theorem construction46_garbled_length_poly (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (he : G.Efficient) (hb : G.IsBlindGarb) :
    PolyTimeOn C46Input.code (fun a => encNat (c46L P sC G a.lam a.N)) := by
  obtain ⟨M,hM,heq⟩ := construction46_garbled_length_poly_positive P c hP K sC hK G he hb
  exact ⟨M,hM,fun a => heq ⟨(a.lam,a.N),a.hLam,a.hN⟩⟩

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def prfSetupCode (measure : Str → Str) (w : Str) : Str :=
  BeyondDS.tup [(BeyondDS.untup w).getD 0 [],measure w]

private def garbSetupCode (w : Str) : Str :=
  let f := BeyondDS.untup w
  BeyondDS.tup [f.getD 0 [],f.getD 1 [],f.getD 2 []]

private theorem prfSetupCode_poly (measure : Str → Str) (h : PolyTimeComputable measure) :
    PolyTimeComputable (prfSetupCode measure) := by
  have hp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable h
  apply stock_of_listPoly
  unfold prfSetupCode
  fun_prop

private theorem garbSetupCode_poly : PolyTimeComputable garbSetupCode := by
  apply stock_of_listPoly
  unfold garbSetupCode
  fun_prop

/-- Construction 4.6's exact original master-key generation is a single polynomial-time
finite-coin sampler on its positive domain. The CRS is not used by this algorithm. -/
theorem pptSampler_construction46_mskgen (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (hF : F.Efficient) (G : Garb) (he : G.Efficient) (hb : G.IsBlindGarb) :
    PPTSampler C46Input.code (fun a => (construction46 P K sC H F G).mskgen a.lam a.N []) := by
  let ld (a : C46Input) := c46L P sC G a.lam a.N
  let gd (a : C46Input) := sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N)
  let inLen (a : C46Input) := c46InLen P a.lam a.N
  obtain ⟨measure,hM,eqM⟩ := construction46_garbled_length_poly P c hP K sC hK G he hb
  obtain ⟨dim,hD,eqD⟩ := construction46_dimension_codes_poly P c hP K sC hK
  have hPrf : PolyTimeOn C46Input.code (fun a => BeyondDS.tup [encNat a.lam,encNat (ld a)]) := by
    refine ⟨prfSetupCode measure,prfSetupCode_poly measure hM,?_⟩
    intro a
    have hm : measure a.code = encNat (ld a) := eqM a
    simp [prfSetupCode,C46Input.code, show measure (BeyondDS.tup [encNat a.lam,encBin a.N]) =
      encNat (ld a) from hm]
  have hGarb : PolyTimeOn C46Input.code (fun a => BeyondDS.tup [encNat a.lam,encNat (gd a),encNat (inLen a)]) := by
    refine ⟨fun w => garbSetupCode (dim w),composeConstruction garbSetupCode_poly hD,?_⟩
    intro a
    change garbSetupCode (dim a.code) = _
    rw [eqD]
    simp [garbSetupCode,gd,inLen]
  obtain ⟨f,p,hf,eqF⟩ := hF.1
  obtain ⟨g,q,hg,eqG⟩ := he.1
  have hf' : PPTSampler (fun a : C46Input => BeyondDS.tup [encNat a.lam,encNat (ld a)])
      (fun a => F.setup a.lam (ld a)) := ⟨f,p,hf,fun a => eqF (a.lam,ld a)⟩
  have hg' : PPTSampler (fun a : C46Input => BeyondDS.tup [encNat a.lam,encNat (gd a),encNat (inLen a)])
      (fun a => G.setup a.lam (gd a) (inLen a)) := ⟨g,q,hg,fun a => eqG (a.lam,gd a,inLen a)⟩
  exact pptSampler_tuple_two _ _ _ (pptSampler_recode _ _ _ hPrf hf') (pptSampler_recode _ _ _ hGarb hg')

private def prependUnaryLength (measure : Str → Str) (w : Str) : Str :=
  let lam := (BeyondDS.untup w).getD 0 []
  lam.take (BeyondDS.decNat lam) ++ measure w

private theorem prependUnaryLength_poly (f : Str → Str) (hf : PolyTimeComputable f) :
    PolyTimeComputable (prependUnaryLength f) := by
  have hp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hf
  apply stock_of_listPoly
  unfold prependUnaryLength
  dsimp only
  fun_prop

/-- Exact raw public-key ciphertexts use the combined nonce and garbling width. Their original
uniform law has a single finite-coin PPT implementation on the positive domain. -/
theorem pptSampler_construction46_raw_pk (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (he : G.Efficient) (hb : G.IsBlindGarb) :
    PPTSampler C46Input.code (fun a => AvgPHETH.uniformDist (a.lam + c46L P sC G a.lam a.N)) := by
  obtain ⟨measure,hM,eqM⟩ := construction46_garbled_length_poly P c hP K sC hK G he hb
  apply pptSampler_uniform_of_unary
  refine ⟨prependUnaryLength measure,prependUnaryLength_poly measure hM,?_⟩
  intro a
  have hl : (encNat a.lam).take a.lam = List.replicate a.lam true := by
    unfold encNat
    exact List.take_left' List.length_replicate
  simp only [prependUnaryLength,show BeyondDS.untup a.code = [encNat a.lam,encBin a.N] by simp [C46Input.code],
    List.getD_cons_zero,BeyondDS.decNat_encNat_checked,hl,eqM]
  simp only [encNat,List.replicate_add,List.append_assoc]

end PPSLattice.FiniteCoins

namespace PPSLattice
private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt_total (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

theorem take_drop_ofFn_blocks {α : Type} {n : ℕ} (w : ℕ) (v : Fin n → List α)
    (hw : ∀ i, (v i).length = w) (i : Fin n) :
    (((List.ofFn v).flatten.drop (i.val*w)).take w) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((v 0 ++ _).drop (0*w)).take w = v 0
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' (hw 0)
    · change ((v 0 ++ _).drop ((j.val+1)*w)).take w = v j.succ
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw 0)]
      exact ih (fun k => v k.succ) (fun k => hw k.succ) j

@[simp] theorem decVec_encVec_checked (q k : ℕ) [NeZero q] (v : Fin k → ZMod q) :
    decVec q (Nat.clog 2 q) k (encVec q v) = v := by
  funext j
  unfold decVec encVec
  rw [take_drop_ofFn_blocks _ _ (by intro i; simp [AvoidPlast.fixedBits])]
  rw [decBin_fixedBits_of_lt_total _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
  exact ZMod.natCast_zmod_val _

private theorem encMat_as_encVec (q a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encMat q A =
      encVec q (fun t : Fin (a*b) => A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * b + j.val, by
      calc
        i.val * b + j.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ a*b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  simp [hj]

@[simp] theorem decMat_encMat_checked (q a b : ℕ) [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) : decMat q a b (encMat q A) = A := by
  rw [encMat_as_encVec]
  unfold decMat
  rw [decVec_encVec_checked]
  ext i j
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = A i j
  simp

end PPSLattice

namespace PPSLattice.FiniteCoins
theorem rawToCipherTuple_append (lam : ℕ) (t T : Str) (h : t.length = lam) :
    rawToCipherTuple lam (t ++ T) = BeyondDS.tup [t,T] := by
  unfold rawToCipherTuple
  rw [← h, List.take_left, List.drop_left]
end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins
def kgenBudget (w parsed : Str) : Str := squareClock (squareClock (true :: (w++parsed)))

theorem kgenBudget_length (w parsed : Str) : (kgenBudget w parsed).length = (1+w.length+parsed.length)^4 := by
  simp [kgenBudget]
  ring

def kgenUnary (clock : Str) (x : ℕ) : Str := boundedReplicate clock x true ++ [false]

theorem kgenUnary_exact (clock : Str) (x : ℕ) (h : x ≤ clock.length) :
    kgenUnary clock x = encNat x := by simp [kgenUnary,boundedReplicate_of_le _ _ _ h,encNat]

theorem kgenUnary_poly : Poly (fun x : Str × ℕ => kgenUnary x.1 x.2) := by
  unfold kgenUnary
  fun_prop

def requestFull (prepare : Str → Str) (lam N : Str) : Str :=
  prepare (BeyondDS.tup [lam,N,[],[],encBin 0,[]])

private def kgenMachine (prepare hom garble mem : Str → Str) (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let lamW := fields.getD 0 []
  let NW := fields.getD 1 []
  let N := decBin NW
  if N = 0 then [] else
    let prepared := requestFull prepare lamW NW
    let nuQu := BeyondDS.untup ((BeyondDS.untup prepared).getD 6 [])
    let nW := nuQu.getD 0 []
    let qW := nuQu.getD 1 []
    let n := BeyondDS.decNat nW
    let q := decBin qW
    let ell := Nat.clog 2 N
    let m := n * Nat.clog 2 q
    let clock := kgenBudget w prepared
    let normalize := normalizeMatrix clock q n (ell*m) (fields.getD 2 [])
    let C := mem (BeyondDS.tup [NW,fields.getD 4 []])
    let asCode := hom (BeyondDS.tup [qW,nW,kgenUnary clock m,kgenUnary clock ell,normalize,C])
    let keys := BeyondDS.untup (fields.getD 3 [])
    BeyondDS.tup [keys.getD 0 [],garble (BeyondDS.tup [keys.getD 1 [],asCode])]

private theorem kgenMachine_poly (prep hom garble mem : Str → Str)
    (hP : PolyTimeComputable prep) (hH : PolyTimeComputable hom) (hG : PolyTimeComputable garble) (hMem : PolyTimeComputable mem) :
    PolyTimeComputable (kgenMachine prep hom garble mem) := by
  have hp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hP
  have hh := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hH
  have hg := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hG
  have hmem := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hMem
  apply stock_of_listPoly
  let fields := BeyondDS.untup
  have hf : Poly fields := poly_untup
  let lamW (w : Str) := (fields w).getD 0 []
  let NW (w : Str) := (fields w).getD 1 []
  have hLam : Poly lamW := by unfold lamW; fun_prop
  have hNW : Poly NW := by unfold NW; fun_prop
  let N (w : Str) := decBin (NW w)
  have hN : Poly N := by unfold N; fun_prop
  let prepW (w : Str) := requestFull prep (lamW w) (NW w)
  have hPrep : Poly prepW := by unfold prepW requestFull; fun_prop
  let nuQu (w : Str) := BeyondDS.untup ((BeyondDS.untup (prepW w)).getD 6 [])
  have hNuQu : Poly nuQu := by unfold nuQu; fun_prop
  let nW (w : Str) := (nuQu w).getD 0 []
  let qW (w : Str) := (nuQu w).getD 1 []
  have hNW' : Poly nW := by unfold nW; fun_prop
  have hQW : Poly qW := by unfold qW; fun_prop
  let n (w : Str) := BeyondDS.decNat (nW w)
  let q (w : Str) := decBin (qW w)
  let ell (w : Str) := Nat.clog 2 (N w)
  let m (w : Str) := n w * Nat.clog 2 (q w)
  have hn : Poly n := by unfold n; fun_prop
  have hq : Poly q := by unfold q; fun_prop
  have hEll : Poly ell := by unfold ell; fun_prop
  have hm : Poly m := by unfold m; fun_prop
  let clock (w : Str) := kgenBudget w (prepW w)
  have hClock : Poly clock := by unfold clock kgenBudget; fun_prop
  let crs (w : Str) := (fields w).getD 2 []
  have hCRS : Poly crs := by unfold crs; fun_prop
  let normalize (w : Str) := normalizeMatrix (clock w) (q w) (n w) (ell w*m w) (crs w)
  have hNorm : Poly normalize := Poly.comp
    (f := fun x : Str × ℕ × ℕ × ℕ × Str => normalizeMatrix x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (g := fun w => (clock w,q w,n w,ell w*m w,crs w))
    normalizeMatrix_poly (by fun_prop)
  let membership (w : Str) := mem (BeyondDS.tup [NW w,(fields w).getD 4 []])
  have hMember : Poly membership := by
    exact Poly.comp (f := mem) (g := fun w => BeyondDS.tup [NW w,(fields w).getD 4 []])
      hmem (by fun_prop)
  let mW (w : Str) := kgenUnary (clock w) (m w)
  let ellW (w : Str) := kgenUnary (clock w) (ell w)
  have hmW : Poly mW := Poly.comp (f := fun x : Str × ℕ => kgenUnary x.1 x.2) kgenUnary_poly (Poly.pair hClock hm)
  have hEllW : Poly ellW := Poly.comp (f := fun x : Str × ℕ => kgenUnary x.1 x.2) kgenUnary_poly (Poly.pair hClock hEll)
  let asCode (w : Str) := hom (BeyondDS.tup [qW w,nW w,mW w,ellW w,normalize w,membership w])
  have hAS : Poly asCode := by unfold asCode; fun_prop
  let keys (w : Str) := BeyondDS.untup ((fields w).getD 3 [])
  have hKeys : Poly keys := by unfold keys; fun_prop
  change Poly (fun w => if N w = 0 then [] else
    BeyondDS.tup [(keys w).getD 0 [],garble (BeyondDS.tup [(keys w).getD 1 [],asCode w])])
  fun_prop

theorem kgenBudget_bounds (w p : Str) (ell n k : ℕ)
    (hE : ell ≤ w.length) (hN : n ≤ p.length) (hK : k ≤ p.length) :
    k ≤ (kgenBudget w p).length ∧ n ≤ (kgenBudget w p).length ∧
    ell ≤ (kgenBudget w p).length ∧ n*k ≤ (kgenBudget w p).length ∧
    ell*(n*k) ≤ (kgenBudget w p).length := by
  let b := 1+w.length+p.length
  have pos : 0 < b := by dsimp [b]; omega
  have hEll : ell ≤ b := by dsimp [b]; omega
  have hn : n ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b]; omega
  have hpow (d : ℕ) (hd : d ≤ 4) : b^d ≤ b^4 := Nat.pow_le_pow_right pos hd
  have h1 : b ≤ b^4 := by simpa only [pow_one] using hpow 1 (by decide)
  have h2 : n*k ≤ b^2 := by simpa only [pow_two] using Nat.mul_le_mul hn hk
  have h3 : ell*(n*k) ≤ b^3 := by
    simpa only [pow_succ,Nat.mul_comm] using Nat.mul_le_mul hEll h2
  rw [kgenBudget_length]
  exact ⟨hk.trans h1,hn.trans h1,hEll.trans h1,h2.trans (hpow _ (by decide)),
    h3.trans (hpow _ (by decide))⟩

/-- Exact polynomial fair-coin (in fact deterministic) key generation for the finite
scheme, extending the original rule with a fixed output only at zero population. -/
theorem pptSampler_construction46FiniteKGen (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (G : Garb) (hG : G.Efficient) :
    PPTSampler kgenInputCode (construction46FiniteKGen P K sC H F G) := by
  obtain ⟨prep,hPrep,hPrepare⟩ := sourcePreparedSkEnc_poly P c hP
  obtain ⟨hom,hHom,eqHom⟩ := hH.1
  obtain ⟨garble,hGarble,eqGarble⟩ := hG.2.1
  obtain ⟨mem,hMem,eqMem⟩ := membershipCircuitCode_polyTimeOn
  have mem_eq (N : ℕ) (S : Finset ℕ) :
      mem (BeyondDS.tup [encBin N,encSet S]) = (memCircuit N S).code := eqMem (N,S)
  let output (a : KGenInput) := kgenMachine prep hom garble mem (kgenInputCode a)
  have hp : PPTSampler kgenInputCode (fun a => PMF.pure (output a)) :=
    pptSampler_pure _ _ ⟨kgenMachine prep hom garble mem,kgenMachine_poly _ _ _ _ hPrep hHom hGarble hMem,fun _ => rfl⟩
  convert hp using 1
  funext a
  rcases a with ⟨lam,N,crs,msk,S⟩
  let args : KGenInput := (lam,N,crs,msk,S)
  let w := kgenInputCode args
  let a0 : SkEncInput := (lam,N,[],[],0,[])
  let pr := (sourcePreparedSkEnc P a0).code
  have hpEq : requestFull prep (encNat lam) (encBin N) = pr := hPrepare a0
  by_cases h0 : N = 0
  · simp [construction46FiniteKGen,output,kgenMachine,kgenInputCode,h0]
  let n := P.n lam N
  let q := P.q lam N
  let ell := Nat.clog 2 N
  let k := Nat.clog 2 q
  let m := P.m lam N
  let clk := kgenBudget w pr
  have hNCode : (BeyondDS.untup w).getD 1 [] = encBin N := by simp [w,kgenInputCode,args]
  have hE : ell ≤ w.length := by
    have hCl : ell ≤ (encBin N).length := by simpa [ell] using clog_decBin_le_length (encBin N)
    exact hCl.trans (hNCode ▸ BeyondDS.untup_field_length_le w 1)
  have hDims : (BeyondDS.untup pr).getD 6 [] = BeyondDS.tup [encNat n,encBin q] := by
    simp [pr,PreparedSkEnc.code,sourcePreparedSkEnc,a0,h0,n,q]
  have hQWord : (BeyondDS.untup ((BeyondDS.untup pr).getD 6 [])).getD 1 [] = encBin q := by
    rw [hDims]
    simp
  have hNWord : (BeyondDS.untup ((BeyondDS.untup pr).getD 6 [])).getD 0 [] = encNat n := by
    rw [hDims]
    simp
  have hNLen : n ≤ pr.length := by
    have h₁ : n ≤ (encNat n).length := by simp [encNat]
    have h₂ : (encNat n).length ≤ ((BeyondDS.untup pr).getD 6 []).length :=
      hNWord ▸ BeyondDS.untup_field_length_le ((BeyondDS.untup pr).getD 6 []) 0
    exact h₁.trans (h₂.trans (BeyondDS.untup_field_length_le pr 6))
  have hKLen : k ≤ pr.length := by
    have h₁ : k ≤ (encBin q).length := by simpa [k] using clog_decBin_le_length (encBin q)
    have h₂ : (encBin q).length ≤ ((BeyondDS.untup pr).getD 6 []).length :=
      hQWord ▸ BeyondDS.untup_field_length_le ((BeyondDS.untup pr).getD 6 []) 1
    exact h₁.trans (h₂.trans (BeyondDS.untup_field_length_le pr 6))
  obtain ⟨hk,hn,hEll,hm,hd⟩ := kgenBudget_bounds w pr ell n k hE hNLen hKLen
  have hMat : normalizeMatrix clk q n (ell*m) crs = encMat q (decMat q n (ell*m) crs) :=
    normalizeMatrix_eq _ _ _ _ _ hn hd hk
  have hMU : kgenUnary clk m = encNat m := kgenUnary_exact _ _ hm
  have hEU : kgenUnary clk ell = encNat ell := kgenUnary_exact _ _ hEll
  let A := decMat q n (ell*m) crs
  let C := memCircuit N S
  let keys := BeyondDS.untup msk
  have hHWord := eqHom q n m ell A C
  have hGWord := eqGarble (keys.getD 1 [],encMat q (H.evalF q n m ell A C))
  change (construction46FiniteKGen P K sC H F G args) =
    PMF.pure (kgenMachine prep hom garble mem w)
  rw [construction46FiniteKGen,if_neg h0]
  simp only [kgenMachine,w,kgenInputCode,args,BeyondDS.untup_tup_checked,List.getD_cons_zero,
    List.getD_cons_succ,decBin_encBin_checked,if_neg h0,hpEq,hQWord,hNWord,BeyondDS.decNat_encNat_checked,
    mem_eq]
  change PMF.pure (BeyondDS.tup [keys.getD 0 [],G.inpGarb (keys.getD 1 []) (encMat q (H.evalF q n m ell A C))]) =
    PMF.pure (BeyondDS.tup [keys.getD 0 [],garble (BeyondDS.tup [keys.getD 1 [],
      hom (BeyondDS.tup [encBin q,encNat n,kgenUnary clk m,kgenUnary clk ell,normalizeMatrix clk q n (ell*m) crs,C.code])])])
  rw [hMU,hEU,hMat,hHWord,hGWord]
end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PPSLattice.FiniteCoins

/-- Read a bit of the projected matrix's gadget inverse directly from the garbled output. -/
def gadgetBit (q n lam : ℕ) (out : Str) (cLen r j : ℕ) : Bool :=
  let k := Nat.clog 2 q
  let wd := k+lam
  r < k*n && (residueAt q wd (out.drop (cLen*wd)) ((r/k)*lam+j)).testBit (r%k)

@[fun_prop] theorem gadgetBit_poly :
    Poly (fun p : ℕ × ℕ × ℕ × Str × ℕ × ℕ × ℕ =>
      gadgetBit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  unfold gadgetBit
  fun_prop

private abbrev DecoderData := Str × ℕ × ℕ × ℕ × ℕ × ℕ × Str × Str

private def rowNoise (p : DecoderData) (j a : ℕ) : ℕ :=
  let (clock,q,n,lam,cLen,m,out,hs) := p
  let k := Nat.clog 2 q
  ((boundedRange clock m).map fun r =>
    if gadgetBit q n lam out cLen r j then residueAt q k hs (a*m+r) else 0).sum

private theorem poly_sum_native {α : Type} [Coding α] {f : α → List ℕ} (h : Poly f) :
    Poly (fun x => (f x).sum) := Poly.comp (f := List.sum) poly_nat_sum h

private theorem rowNoise_poly : Poly (fun p : DecoderData × ℕ × ℕ => rowNoise p.1 p.2.1 p.2.2) := by
  unfold rowNoise
  dsimp only
  apply poly_sum_native
  have gadgetBit_apply {α : Type} [Coding α] {q n lam cLen r j : α → ℕ} {out : α → Str}
      (hq : Poly q) (hn : Poly n) (hl : Poly lam) (ho : Poly out) (hc : Poly cLen)
      (hr : Poly r) (hj : Poly j) : Poly (fun x => gadgetBit (q x) (n x) (lam x) (out x) (cLen x) (r x) (j x)) :=
    Poly.comp gadgetBit_poly (Poly.pair hq (Poly.pair hn (Poly.pair hl (Poly.pair ho (Poly.pair hc (Poly.pair hr hj))))))
  have residue_apply {α : Type} [Coding α] {q wd j : α → ℕ} {out : α → Str}
      (hq : Poly q) (hw : Poly wd) (ho : Poly out) (hj : Poly j) :
      Poly (fun x => residueAt (q x) (wd x) (out x) (j x)) :=
    Poly.comp residueAt_poly (Poly.pair hq (Poly.pair hw (Poly.pair ho hj)))
  fun_prop

private def allNoise (p : DecoderData) (j : ℕ) : ℕ :=
  let (clock,q,_,lam,cLen,_,out,_) := p
  ((boundedRange clock cLen).map fun a =>
    residueAt q (Nat.clog 2 q+lam) out a * rowNoise p j a).sum

private theorem allNoise_poly : Poly (fun x : DecoderData × ℕ => allNoise x.1 x.2) := by
  unfold allNoise
  dsimp only
  apply poly_sum_native
  have row {α : Type} [Coding α] {p : α → DecoderData} {j a : α → ℕ}
      (hp : Poly p) (hj : Poly j) (ha : Poly a) :
      Poly (fun x => rowNoise (p x) (j x) (a x)) := by
    exact Poly.comp (f := fun x : DecoderData × ℕ × ℕ => rowNoise x.1 x.2.1 x.2.2)
      rowNoise_poly (Poly.pair hp (Poly.pair hj ha))
  have residue_apply {α : Type} [Coding α] {q wd j : α → ℕ} {out : α → Str}
      (hq : Poly q) (hw : Poly wd) (ho : Poly out) (hj : Poly j) :
      Poly (fun x => residueAt (q x) (wd x) (out x) (j x)) :=
    Poly.comp residueAt_poly (Poly.pair hq (Poly.pair hw (Poly.pair ho hj)))
  fun_prop

private def recoveryBit (p : DecoderData) (j : ℕ) : Bool :=
  let (_,q,n,lam,cLen,_,out,_) := p
  let wd := Nat.clog 2 q+lam
  let d := residueAt q wd (out.drop ((cLen+n*lam)*wd)) j
  let t := (d+q-allNoise p j%q)%q
  (4*t+q)/(2*q)%2 = 1

private theorem recoveryBit_poly : Poly (fun x : DecoderData × ℕ => recoveryBit x.1 x.2) := by
  unfold recoveryBit
  dsimp only
  have hNoise := allNoise_poly
  have residue_apply {α : Type} [Coding α] {q wd j : α → ℕ} {out : α → Str}
      (hq : Poly q) (hw : Poly wd) (ho : Poly out) (hj : Poly j) :
      Poly (fun x => residueAt (q x) (wd x) (out x) (j x)) :=
    Poly.comp residueAt_poly (Poly.pair hq (Poly.pair hw (Poly.pair ho hj)))
  fun_prop

/-- The rounding mask reconstructed from the garbled evaluation and homomorphic decode matrix. -/
def recoveredMask (clock : Str) (q n lam cLen m : ℕ) (out hs : Str) : Str :=
  (boundedRange clock lam).map (recoveryBit (clock,q,n,lam,cLen,m,out,hs))

theorem recoveredMask_poly : Poly (fun x : DecoderData =>
    recoveredMask x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2) := by
  unfold recoveredMask
  have h : Poly (fun x : DecoderData × ℕ => recoveryBit x.1 x.2) := recoveryBit_poly
  fun_prop

private theorem range_sum_as_fin (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  have hRange : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp
  rw [← hRange,List.map_map,← List.ofFn_eq_map,List.sum_ofFn]
  rfl

private theorem finProduct_val {n m : ℕ} (i : Fin n) (j : Fin m) :
    (finProdFinEquiv (i,j)).val = i.val*m+j.val := by
  change j.val+m*i.val = _
  ac_rfl

private theorem gadgetBit_eq (q n lam cLen m : ℕ) (out : Str) (r : Fin m) (j : Fin lam) :
    let wd := Nat.clog 2 q+lam
    let P : Matrix (Fin n) (Fin lam) (ZMod q) := Matrix.of fun i j =>
      decVec q wd (n*lam) (out.drop (cLen*wd)) (finProdFinEquiv (i,j))
    (if gadgetBit q n lam out cLen r.val j.val then (1 : ZMod q) else 0) = gadgetInv q n m P r j := by
  dsimp only
  by_cases hr : r.val < Nat.clog 2 q*n
  · have h := residueAt_eq q (Nat.clog 2 q+lam) (n*lam) (out.drop (cLen*(Nat.clog 2 q+lam)))
      (finProdFinEquiv (⟨r.val/Nat.clog 2 q,Nat.div_lt_of_lt_mul hr⟩,j))
    rw [finProduct_val] at h
    have hv : residueAt q (Nat.clog 2 q+lam) (out.drop (cLen*(Nat.clog 2 q+lam)))
        (r.val/Nat.clog 2 q*lam+j.val) = _ := h
    simp only [gadgetBit,hr,decide_true,Bool.true_and,gadgetInv,dif_pos trivial,Matrix.of_apply,hv]
    rfl
  · simp [gadgetBit,gadgetInv,hr]

private theorem cast_sub_residues (q d z : ℕ) [NeZero q] :
    (d+q-z%q)%q = ((d : ZMod q)-(z : ZMod q)).val := by
  let u := z%q
  have hu : u ≤ q := (Nat.mod_lt _ (NeZero.pos q)).le
  have hCast : ((u : ℕ) : ZMod q) = (z : ZMod q) := by
    have h := ZMod.natCast_zmod_val (z : ZMod q)
    rwa [ZMod.val_natCast] at h
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_sub (show u ≤ d+q by omega),Nat.cast_add,hCast,ZMod.natCast_self,add_zero]

/-- The binary arithmetic recovers the original rounding mask exactly, including on malformed
garbled output words, for the honest shape parameters and homomorphic matrix encoding. -/
theorem recoveredMask_eq (clock : Str) (q n lam cLen m : ℕ) [NeZero q] (out : Str)
    (HS : Matrix (Fin cLen) (Fin m) (ZMod q))
    (hLam : lam ≤ clock.length) (hC : cLen ≤ clock.length) (hM : m ≤ clock.length) :
    let wd := Nat.clog 2 q+lam
    let c := decVec q wd cLen out
    let P : Matrix (Fin n) (Fin lam) (ZMod q) := Matrix.of fun i j =>
      decVec q wd (n*lam) (out.drop (cLen*wd)) (finProdFinEquiv (i,j))
    let d := decVec q wd lam (out.drop ((cLen+n*lam)*wd))
    recoveredMask clock q n lam cLen m out (encMat q HS) =
      List.ofFn (fun j => round2 (d j - ∑ a, c a * (HS * gadgetInv q n m P) a j)) := by
  let wd := Nat.clog 2 q+lam
  let c := decVec q wd cLen out
  let P : Matrix (Fin n) (Fin lam) (ZMod q) := Matrix.of fun i j =>
    decVec q wd (n*lam) (out.drop (cLen*wd)) (finProdFinEquiv (i,j))
  let d := decVec q wd lam (out.drop ((cLen+n*lam)*wd))
  let p : DecoderData := (clock,q,n,lam,cLen,m,out,encMat q HS)
  have hs (a : Fin cLen) (r : Fin m) :
      ((residueAt q (Nat.clog 2 q) (encMat q HS) (a.val*m+r.val) : ℕ) : ZMod q) = HS a r := by
    rw [← finProduct_val a r,residueAt_eq _ _ (cLen*m)]
    change (((decMat q cLen m (encMat q HS) a r).val : ℕ) : ZMod q) = _
    rw [decMat_encMat_checked,ZMod.natCast_zmod_val]
  have hr (j : Fin lam) (a : Fin cLen) :
      ((rowNoise p j.val a.val : ℕ) : ZMod q) = (HS * gadgetInv q n m P) a j := by
    simp only [rowNoise,p,boundedRange_of_le _ _ hM,range_sum_as_fin,Nat.cast_sum,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro r _
    have hBit := gadgetBit_eq q n lam cLen m out r j
    change (if gadgetBit q n lam out cLen r.val j.val then (1 : ZMod q) else 0) =
      gadgetInv q n m P r j at hBit
    rw [← hBit,← hs a r]
    split <;> simp_all [hBit.symm]
  have hNoise (j : Fin lam) :
      ((allNoise p j.val : ℕ) : ZMod q) = ∑ a, c a * (HS * gadgetInv q n m P) a j := by
    simp only [allNoise,p,boundedRange_of_le _ _ hC,range_sum_as_fin,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Nat.cast_mul,residueAt_eq _ _ cLen,ZMod.natCast_zmod_val]
    rw [show ((rowNoise p j.val a.val : ℕ) : ZMod q) = _ from hr j a]
  have hd (j : Fin lam) : ((residueAt q wd (out.drop ((cLen+n*lam)*wd)) j.val : ℕ) : ZMod q) = d j := by
    rw [residueAt_eq _ _ lam,ZMod.natCast_zmod_val]
  have hFinal (j : Fin lam) :
      recoveryBit p j.val = round2 (d j - ∑ a, c a * (HS * gadgetInv q n m P) a j) := by
    simp only [recoveryBit,p,round2]
    rw [cast_sub_residues,show ((residueAt q wd (out.drop ((cLen+n*lam)*wd)) j.val : ℕ) : ZMod q) = d j from hd j]
    rw [show ((allNoise p j.val : ℕ) : ZMod q) = _ from hNoise j]
  have hRange : (List.finRange lam).map Fin.val = List.range lam := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp
  simp only [recoveredMask,boundedRange_of_le _ _ hLam,← hRange,List.map_map,List.ofFn_eq_map]
  apply List.map_congr_left
  intro j _
  exact hFinal j

end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins
private def acceptMember (S : Str) (i : ℕ) : Bool :=
  decide (0 < ((BeyondDS.untup S).filter fun s => decide (decBin s=i)).length)

private theorem acceptMember_poly : Poly (fun x : Str × ℕ => acceptMember x.1 x.2) := by
  unfold acceptMember
  fun_prop

private theorem acceptMember_eq (S : Finset ℕ) (i : ℕ) : acceptMember (encSet S) i = decide (i ∈ S) := by
  have h (ss : List ℕ) :
      0 < ((ss.map encBin).filter fun s => decide (decBin s=i)).length ↔ i ∈ ss := by
    induction ss with
    | nil => simp
    | cons v vs ih =>
      by_cases hv : v = i
      · simp [hv]
      · simp [hv,Ne.symm hv,ih]
  apply Bool.eq_iff_iff.mpr
  simp only [acceptMember,encSet,BeyondDS.untup_tup_checked,decide_eq_true_eq,h,Finset.mem_sort]

private theorem decoderXor_poly : Poly (fun x : Str × Str => xorStr x.1 x.2) := by
  let β := Bool × Bool
  have hX : Poly (fun a : β => xor a.1 a.2) := ⟨PolyProgram.boolXor⟩
  have hMap : Poly (fun x : Str × Str => (x.1.zip x.2).map (fun a : β => xor a.1 a.2)) :=
    Poly.list_map (f := fun (_ : Str × Str) (v : β) => xor v.1 v.2)
      (as := fun x : Str × Str => x.1.zip x.2) (Poly.comp (f := fun a : β => xor a.1 a.2) hX Poly.snd) Poly.list_zip
  refine ⟨hMap.program.congr _ ?_⟩
  rintro ⟨l,r⟩
  exact List.map_zip_eq_zipWith

private def garbledOut (evalPRF evalGarb : Str → Str) (sk ct : Str) : Str :=
  let key := BeyondDS.untup sk
  let ciphertext := BeyondDS.untup ct
  evalGarb (BeyondDS.tup [xorStr (ciphertext.getD 1 [])
    (evalPRF (BeyondDS.tup [key.getD 0 [],ciphertext.getD 0 []])),key.getD 1 []])

private theorem garbledOut_poly (evalPRF evalGarb : Str → Str)
    (hPRF : Poly evalPRF) (hGarb : Poly evalGarb) :
    Poly (fun p : Str × Str => garbledOut evalPRF evalGarb p.1 p.2) := by
  have xorApply {α : Type} [Coding α] {u v : α → Str} (hu : Poly u) (hv : Poly v) :
      Poly (fun a => xorStr (u a) (v a)) :=
    Poly.comp (f := fun x : Str × Str => xorStr x.1 x.2) decoderXor_poly (Poly.pair hu hv)
  unfold garbledOut
  fun_prop

private def decodeMachine (prep hom evalPRF evalGarb mem : Str → Str) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let lamW := fs.getD 0 []
  let NW := fs.getD 1 []
  let N := decBin NW
  let set := fs.getD 3 []
  let i := decBin (fs.getD 5 [])
  if N = 0 ∨ ¬ acceptMember set i then [true] else
    let prepared := requestFull prep lamW NW
    let nuQu := BeyondDS.untup ((BeyondDS.untup prepared).getD 6 [])
    let nW := nuQu.getD 0 []
    let qW := nuQu.getD 1 []
    let n := BeyondDS.decNat nW
    let q := decBin qW
    let lam := BeyondDS.decNat lamW
    let ell := Nat.clog 2 N
    let m := n*Nat.clog 2 q
    let d := ell*m
    let clock := kgenBudget w prepared
    let normalize := normalizeMatrix clock q n d (fs.getD 2 [])
    let C := mem (BeyondDS.tup [NW,set])
    let x := boundedFixedBits clock ell (i-1)
    let hs := hom (BeyondDS.tup [qW,nW,kgenUnary clock m,kgenUnary clock ell,normalize,C,x])
    let out := garbledOut evalPRF evalGarb (fs.getD 4 []) (fs.getD 6 [])
    let h := (out.drop ((d+n*lam+lam)*(Nat.clog 2 q+lam))).take lam
    false :: xorStr h (recoveredMask clock q n lam d m out hs)

private theorem decodeMachine_poly (prep hom evalPRF evalGarb mem : Str → Str)
    (hP : PolyTimeComputable prep) (hH : PolyTimeComputable hom)
    (hF : PolyTimeComputable evalPRF) (hG : PolyTimeComputable evalGarb) (hMem : PolyTimeComputable mem) :
    PolyTimeComputable (decodeMachine prep hom evalPRF evalGarb mem) := by
  have hp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hP
  have hh := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hH
  have he := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hF
  have hg := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hG
  have hmem := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hMem
  apply stock_of_listPoly
  let fs := BeyondDS.untup
  have hf : Poly fs := poly_untup
  let lamW (w : Str) := (fs w).getD 0 []
  let NW (w : Str) := (fs w).getD 1 []
  let set (w : Str) := (fs w).getD 3 []
  let i (w : Str) := decBin ((fs w).getD 5 [])
  have hLamW : Poly lamW := by unfold lamW; fun_prop
  have hNW : Poly NW := by unfold NW; fun_prop
  have hSet : Poly set := by unfold set; fun_prop
  have hi : Poly i := by unfold i; fun_prop
  let N (w : Str) := decBin (NW w)
  have hN : Poly N := by unfold N; fun_prop
  let accepted (w : Str) := acceptMember (set w) (i w)
  have hAccepted : Poly accepted := Poly.comp (f := fun x : Str × ℕ => acceptMember x.1 x.2)
    acceptMember_poly (Poly.pair hSet hi)
  let prepW (w : Str) := requestFull prep (lamW w) (NW w)
  have hPrep : Poly prepW := by unfold prepW requestFull; fun_prop
  let nuQu (w : Str) := BeyondDS.untup ((BeyondDS.untup (prepW w)).getD 6 [])
  have hNuQu : Poly nuQu := by unfold nuQu; fun_prop
  let nW (w : Str) := (nuQu w).getD 0 []
  let qW (w : Str) := (nuQu w).getD 1 []
  have hNW' : Poly nW := by unfold nW; fun_prop
  have hQW : Poly qW := by unfold qW; fun_prop
  let n (w : Str) := BeyondDS.decNat (nW w)
  let q (w : Str) := decBin (qW w)
  let lam (w : Str) := BeyondDS.decNat (lamW w)
  let ell (w : Str) := Nat.clog 2 (N w)
  let m (w : Str) := n w * Nat.clog 2 (q w)
  let d (w : Str) := ell w*m w
  have hn : Poly n := by unfold n; fun_prop
  have hq : Poly q := by unfold q; fun_prop
  have hLam : Poly lam := by unfold lam; fun_prop
  have hEll : Poly ell := by unfold ell; fun_prop
  have hm : Poly m := by unfold m; fun_prop
  have hd : Poly d := by unfold d; fun_prop
  let clock (w : Str) := kgenBudget w (prepW w)
  have hClock : Poly clock := by unfold clock kgenBudget; fun_prop
  let crs (w : Str) := (fs w).getD 2 []
  have hCRS : Poly crs := by unfold crs; fun_prop
  let normalize (w : Str) := normalizeMatrix (clock w) (q w) (n w) (d w) (crs w)
  have hNorm : Poly normalize := Poly.comp
    (f := fun x : Str × ℕ × ℕ × ℕ × Str => normalizeMatrix x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (g := fun w => (clock w,q w,n w,d w,crs w))
    normalizeMatrix_poly (by fun_prop)
  let C (w : Str) := mem (BeyondDS.tup [NW w,set w])
  have hMember : Poly C := Poly.comp (f := mem) (g := fun w => BeyondDS.tup [NW w,set w])
    hmem (by fun_prop)
  let x (w : Str) := boundedFixedBits (clock w) (ell w) (i w-1)
  have hx : Poly x := Poly.comp (g := fun w => (clock w,ell w,i w-1)) poly_boundedFixedBits (by fun_prop)
  let mW (w : Str) := kgenUnary (clock w) (m w)
  let ellW (w : Str) := kgenUnary (clock w) (ell w)
  have hmW : Poly mW := Poly.comp (f := fun x : Str × ℕ => kgenUnary x.1 x.2) kgenUnary_poly (Poly.pair hClock hm)
  have hEllW : Poly ellW := Poly.comp (f := fun x : Str × ℕ => kgenUnary x.1 x.2) kgenUnary_poly (Poly.pair hClock hEll)
  let hs (w : Str) := hom (BeyondDS.tup [qW w,nW w,mW w,ellW w,normalize w,C w,x w])
  have hHS : Poly hs := by unfold hs; fun_prop
  let out (w : Str) := garbledOut evalPRF evalGarb ((fs w).getD 4 []) ((fs w).getD 6 [])
  have hOut : Poly out := Poly.comp (f := fun x : Str × Str => garbledOut evalPRF evalGarb x.1 x.2)
    (g := fun w => ((fs w).getD 4 [],(fs w).getD 6 [])) (garbledOut_poly _ _ he hg) (by fun_prop)
  let h (w : Str) := ((out w).drop ((d w+n w*lam w+lam w)*(Nat.clog 2 (q w)+lam w))).take (lam w)
  have hMessage : Poly h := by unfold h; fun_prop
  let mask (w : Str) := recoveredMask (clock w) (q w) (n w) (lam w) (d w) (m w) (out w) (hs w)
  have hMask : Poly mask := by
    exact Poly.comp (f := fun x : Str × ℕ × ℕ × ℕ × ℕ × ℕ × Str × Str =>
      recoveredMask x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
      (g := fun w => (clock w,q w,n w,lam w,d w,m w,out w,hs w)) recoveredMask_poly (by fun_prop)
  have hXor : Poly (fun w => xorStr (h w) (mask w)) :=
    Poly.comp (f := fun x : Str × Str => xorStr x.1 x.2) decoderXor_poly (Poly.pair hMessage hMask)
  change Poly (fun w => if N w = 0 ∨ ¬ accepted w then [true] else false :: xorStr (h w) (mask w))
  have hRun : Poly (fun w => if N w = 0 then [true] else
      if accepted w then false :: xorStr (h w) (mask w) else [true]) := by fun_prop
  refine ⟨hRun.program.congr _ ?_⟩
  intro w
  by_cases hZero : N w = 0
  · simp [hZero]
  · cases ha : accepted w <;> simp [hZero,ha]

/-- Exact end-to-end deterministic polynomial-time execution of the source decoder on
the honest shape domain, with the zero-population refusal of the finite realization. -/
theorem construction46FiniteDecode_poly (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (hF : F.Efficient) (G : Garb) (hG : G.Efficient) :
    PolyTimeOn decoderInputCode (fun a => RestrictedDec.encOpt (construction46FiniteDecode P K sC H F G a)) := by
  obtain ⟨prep,hPrep,hPrepare⟩ := sourcePreparedSkEnc_poly P c hP
  obtain ⟨hom,hHom,eqHom⟩ := hH.2
  obtain ⟨prf,hPRF,eqPRF⟩ := hF.2.1
  obtain ⟨garb,hGarb,eqGarb⟩ := hG.2.2.2.1
  obtain ⟨mem,hMem,eqMem⟩ := membershipCircuitCode_polyTimeOn
  have mem_eq (N : ℕ) (S : Finset ℕ) :
      mem (BeyondDS.tup [encBin N,encSet S]) = (memCircuit N S).code := eqMem (N,S)
  refine ⟨decodeMachine prep hom prf garb mem,decodeMachine_poly _ _ _ _ _ hPrep hHom hPRF hGarb hMem,?_⟩
  rintro ⟨lam,N,crs,S,sk,i,ct⟩
  let a : DecodeInput := (lam,N,crs,S,sk,i,ct)
  let w := decoderInputCode a
  by_cases hN0 : N=0
  · simp [decodeMachine,decoderInputCode,construction46FiniteDecode,hN0,RestrictedDec.encOpt]
  by_cases hS : i∈S
  · let z : SkEncInput := (lam,N,[],[],0,[])
    let p := (sourcePreparedSkEnc P z).code
    have hpEq : requestFull prep (encNat lam) (encBin N) = p := hPrepare z
    let q := P.q lam N
    let n := P.n lam N
    let ell := Nat.clog 2 N
    let m := P.m lam N
    let d := ell*m
    let k := Nat.clog 2 q
    let clock := kgenBudget w p
    let : NeZero q := ⟨(hP.1 lam N (by omega)).1.ne_zero⟩
    have hNCode : (BeyondDS.untup w).getD 1 [] = encBin N := by simp [w,decoderInputCode,a]
    have hLamCode : (BeyondDS.untup w).getD 0 [] = encNat lam := by simp [w,decoderInputCode,a]
    have hE : ell ≤ w.length := by
      have hL : ell ≤ (encBin N).length := by simpa [ell] using clog_decBin_le_length (encBin N)
      exact hL.trans (hNCode ▸ BeyondDS.untup_field_length_le w 1)
    have hL : lam ≤ clock.length := by
      have h₁ : lam ≤ (encNat lam).length := by simp [encNat]
      have h₂ := h₁.trans (hLamCode ▸ BeyondDS.untup_field_length_le w 0)
      have h₃ : lam ≤ 1+w.length+p.length := by omega
      unfold clock
      rw [kgenBudget_length]
      exact h₃.trans (by simpa only [pow_one] using
        Nat.pow_le_pow_right (by omega : 0 < 1+w.length+p.length) (by decide : 1 ≤ 4))
    have hDims : (BeyondDS.untup p).getD 6 [] = BeyondDS.tup [encNat n,encBin q] := by
      simp [p,PreparedSkEnc.code,sourcePreparedSkEnc,z,hN0,n,q]
    have hQWord : (BeyondDS.untup ((BeyondDS.untup p).getD 6 [])).getD 1 [] = encBin q := by
      rw [hDims]
      simp
    have hNWord : (BeyondDS.untup ((BeyondDS.untup p).getD 6 [])).getD 0 [] = encNat n := by
      rw [hDims]
      simp
    have hNLen : n ≤ p.length := by
      have h₁ : n ≤ (encNat n).length := by simp [encNat]
      have h₂ : (encNat n).length ≤ ((BeyondDS.untup p).getD 6 []).length :=
        hNWord ▸ BeyondDS.untup_field_length_le ((BeyondDS.untup p).getD 6 []) 0
      exact h₁.trans (h₂.trans (BeyondDS.untup_field_length_le p 6))
    have hKLen : k ≤ p.length := by
      have h₁ : k ≤ (encBin q).length := by simpa [k] using clog_decBin_le_length (encBin q)
      have h₂ : (encBin q).length ≤ ((BeyondDS.untup p).getD 6 []).length :=
        hQWord ▸ BeyondDS.untup_field_length_le ((BeyondDS.untup p).getD 6 []) 1
      exact h₁.trans (h₂.trans (BeyondDS.untup_field_length_le p 6))
    obtain ⟨hk,hn,hEll,hm,hd⟩ := kgenBudget_bounds w p ell n k hE hNLen hKLen
    have hMat : normalizeMatrix clock q n d crs = encMat q (decMat q n d crs) :=
      normalizeMatrix_eq _ _ _ _ _ hn hd hk
    have hMU : kgenUnary clock m = encNat m := kgenUnary_exact _ _ hm
    have hEU : kgenUnary clock ell = encNat ell := kgenUnary_exact _ _ hEll
    have hVec : boundedFixedBits clock ell (i-1) = encvec N i := boundedFixedBits_of_le _ _ _ hEll
    let A := decMat q n d crs
    let HS := H.evalFX q n m ell A (memCircuit N S) (encvec N i)
    have hHWord := eqHom q n m ell A (memCircuit N S) (encvec N i)
    let keys := BeyondDS.untup sk
    let ciphertext := BeyondDS.untup ct
    let mask := F.eval (keys.getD 0 []) (ciphertext.getD 0 [])
    let cg := xorStr (ciphertext.getD 1 []) mask
    let out := G.eval cg (keys.getD 1 [])
    have hOut : garbledOut prf garb sk ct = out := by
      have he := eqPRF (keys.getD 0 [],ciphertext.getD 0 [])
      have hg := eqGarb (cg,keys.getD 1 [])
      change garbledOut prf garb sk ct = G.eval cg (keys.getD 1 [])
      unfold garbledOut
      change garb (BeyondDS.tup [xorStr (ciphertext.getD 1 []) (prf (BeyondDS.tup [keys.getD 0 [],ciphertext.getD 0 []])),
        keys.getD 1 []]) = _
      change prf (BeyondDS.tup [keys.getD 0 [],ciphertext.getD 0 []]) = mask at he
      rw [he]
      exact hg
    have hMask := recoveredMask_eq clock q n lam d m out HS hL hd hm
    change decodeMachine prep hom prf garb mem w =
      RestrictedDec.encOpt (construction46FiniteDecode P K sC H F G a)
    simp only [decodeMachine,w,decoderInputCode,a,BeyondDS.untup_tup_checked,List.getD_cons_zero,
      List.getD_cons_succ,decBin_encBin_checked,acceptMember_eq,hN0,hS,not_false_eq_true,
      decide_true,not_true_eq_false,or_false,if_false,hpEq,hQWord,hNWord,BeyondDS.decNat_encNat_checked,
      mem_eq,hOut,construction46FiniteDecode,construction46,if_pos hS,RestrictedDec.encOpt]
    change false :: xorStr ((out.drop ((d+n*lam+lam)*(k+lam))).take lam)
      (recoveredMask clock q n lam d m out
        (hom (BeyondDS.tup [encBin q,encNat n,kgenUnary clock m,kgenUnary clock ell,
          normalizeMatrix clock q n d crs,(memCircuit N S).code,boundedFixedBits clock ell (i-1)]))) = _
    rw [hMU,hEU,hMat,hVec,hHWord,hMask]
    rfl
  · simp [decodeMachine,decoderInputCode,construction46FiniteDecode,construction46,acceptMember_eq,hN0,hS,
      RestrictedDec.encOpt]
end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins
private def totalPositiveMachine (M : Str → Str) (w : Str) : Str :=
  let fields := BeyondDS.untup ((BeyondDS.untup w).getD 0 [])
  if BeyondDS.decNat (fields.getD 0 []) = 0 then []
  else if decBin (fields.getD 1 []) = 0 then [] else M w

private theorem totalPositiveMachine_poly (M : Str → Str) (hM : PolyTimeComputable M) :
    PolyTimeComputable (totalPositiveMachine M) := by
  have hp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  apply stock_of_listPoly
  unfold totalPositiveMachine
  fun_prop

private def pairParameters (a : ℕ × ℕ) : Str := BeyondDS.tup [encNat a.1,encBin a.2]

private theorem pptSampler_extendPositive (law : C46Input → PMF Str)
    (h : PPTSampler C46Input.code law) :
    PPTSampler pairParameters (fun a =>
      if hp : 1 ≤ a.1 ∧ 1 ≤ a.2 then law ⟨a.1,a.2,hp.1,hp.2⟩ else PMF.pure []) := by
  obtain ⟨M,p,hM,eqM⟩ := h
  refine ⟨totalPositiveMachine M,p,totalPositiveMachine_poly M hM,?_⟩
  rintro ⟨lam,N⟩
  by_cases hl : lam=0
  · simp [pairParameters,totalPositiveMachine,hl]
    exact (PMF.map_const _ _).symm
  by_cases hn : N=0
  · simp [pairParameters,totalPositiveMachine,hl,hn]
    exact (PMF.map_const _ _).symm
  have hp : 1 ≤ lam ∧ 1 ≤ N := ⟨by omega,by omega⟩
  simp only [pairParameters,dif_pos hp,totalPositiveMachine,BeyondDS.untup_tup_checked,
    List.getD_cons_zero,List.getD_cons_succ,BeyondDS.decNat_encNat_checked,decBin_encBin_checked,if_neg hl,if_neg hn]
  exact eqM ⟨lam,N,hp.1,hp.2⟩

private def projectPairParameters (w : Str) : Str :=
  let p := BeyondDS.untup w
  BeyondDS.tup [p.getD 0 [],p.getD 1 []]

private theorem projectPairParameters_poly : PolyTimeComputable projectPairParameters := by
  apply stock_of_listPoly
  unfold projectPairParameters
  fun_prop

private def encodeTupleCipher (p : Str × Str) : Str :=
  rawToCipherTuple (BeyondDS.decNat ((BeyondDS.untup p.1).getD 0 [])) p.2

private theorem encodeTupleCipher_poly : Poly encodeTupleCipher := by
  unfold encodeTupleCipher rawToCipherTuple
  fun_prop

private theorem map_bind_same_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [show p a = 0 by simpa [PMF.mem_support_iff] using ha,zero_mul,zero_mul]

private theorem publicCipher_encode (lam len : ℕ) :
    (AvgPHETH.uniformDist (lam+len)).map (rawToCipherTuple lam) =
      (AvgPHETH.uniformDist lam).bind (fun t =>
        (AvgPHETH.uniformDist len).map (fun T => BeyondDS.tup [t,T])) := by
  rw [← uniformDist_bind_append,PMF.map_bind]
  apply map_bind_same_support
  intro t ht
  rw [PMF.map_comp]
  have htL : t.length = lam := by
    obtain ⟨coin,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
    exact List.length_ofFn
  simp only [Function.comp_def,rawToCipherTuple_append _ _ _ htL]

private theorem pptSampler_tuplePublicPositive (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (G : Garb) (hG : G.Efficient) (hb : G.IsBlindGarb) :
    PPTSampler C46Input.code (fun a => (construction46 P K sC H F G).pkEnc a.lam a.N [] 0) := by
  have h := pptSampler_map_code encodeTupleCipher encodeTupleCipher_poly
    (pptSampler_construction46_raw_pk P c hP K sC hK G hG hb)
  convert h using 1
  funext a
  simp only [encodeTupleCipher,C46Input.code,BeyondDS.untup_tup_checked,List.getD_cons_zero,
    BeyondDS.decNat_encNat_checked]
  exact (publicCipher_encode a.lam (c46L P sC G a.lam a.N)).symm

/-- All six components of the concrete completed finite-coin PPS have their original efficient
input syntax and each sampled law has an exact single finite fair tape implementation. -/
theorem totalFiniteConstruction46_efficient (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (hF : F.Efficient) (G : Garb) (hG : G.Efficient)
    (hb : G.IsBlindGarb) : (totalFiniteConstruction46 P K sC H F G).Efficient := by
  refine ⟨pptSampler_construction46FiniteGSetup P c hP,?_,?_,
    pptSampler_construction46FiniteKGen P c hP K sC H hH F G hG,
    pptSampler_construction46FiniteSkEnc P c hP K sC hK F hF G hG,
    construction46FiniteDecode_poly P c hP K sC H hH F hF G hG⟩
  · let inCode (a : ℕ × ℕ × Str) := BeyondDS.tup [encNat a.1,encBin a.2.1,a.2.2]
    let pair (a : ℕ × ℕ × Str) := (a.1,a.2.1)
    have hPre : PolyTimeOn inCode (fun a => pairParameters (pair a)) := by
      refine ⟨projectPairParameters,projectPairParameters_poly,?_⟩
      intro a
      simp [projectPairParameters,inCode,pairParameters,pair]
    let law (a : C46Input) := (construction46 P K sC H F G).mskgen a.lam a.N []
    obtain ⟨M,p,hM,eqM⟩ := pptSampler_extendPositive law
      (pptSampler_construction46_mskgen P c hP K sC hK H F hF G hG hb)
    apply pptSampler_recode inCode (fun a => pairParameters (pair a)) _ hPre
    refine ⟨M,p,hM,?_⟩
    rintro ⟨lam,N,crs⟩
    have he := eqM (lam,N)
    change (totalFiniteConstruction46 P K sC H F G).mskgen lam N crs = _
    by_cases hp : 1 ≤ lam ∧ 1 ≤ N
    · have hn : ¬ (lam=0 ∨ N=0) := by omega
      simpa [pair,totalFiniteConstruction46,finiteConstruction46,construction46,hn,hp,law] using he
    · have hn : lam=0 ∨ N=0 := by omega
      simpa [pair,totalFiniteConstruction46,finiteConstruction46,construction46,hn,hp,law] using he
  · let inCode (a : ℕ × ℕ × Str × ℕ) := BeyondDS.tup [encNat a.1,encBin a.2.1,a.2.2.1,encBin a.2.2.2]
    let pair (a : ℕ × ℕ × Str × ℕ) := (a.1,a.2.1)
    have hPre : PolyTimeOn inCode (fun a => pairParameters (pair a)) := by
      refine ⟨projectPairParameters,projectPairParameters_poly,?_⟩
      intro a
      simp [projectPairParameters,inCode,pairParameters,pair]
    let law (a : C46Input) := (construction46 P K sC H F G).pkEnc a.lam a.N [] 0
    obtain ⟨M,p,hM,eqM⟩ := pptSampler_extendPositive law
      (pptSampler_tuplePublicPositive P c hP K sC hK H F G hG hb)
    apply pptSampler_recode inCode (fun a => pairParameters (pair a)) _ hPre
    refine ⟨M,p,hM,?_⟩
    rintro ⟨lam,N,crs,i⟩
    have he := eqM (lam,N)
    change (totalFiniteConstruction46 P K sC H F G).pkEnc lam N crs i = _
    by_cases hp : 1 ≤ lam ∧ 1 ≤ N
    · have hn : ¬ (lam=0 ∨ N=0) := by omega
      simpa [pair,totalFiniteConstruction46,finiteConstruction46,construction46,hn,hp,law] using he
    · have hn : lam=0 ∨ N=0 := by omega
      simpa [pair,totalFiniteConstruction46,finiteConstruction46,construction46,hn,hp,law] using he

theorem totalFiniteConstruction46_correct (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Valid c) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (hGuard : ∀ lam N, 1 ≤ lam → 1 ≤ N → 4*P.B lam N+3 < P.q lam N)
    (hBudget : ∀ lam N, 1 ≤ lam → 1 ≤ N →
      smudgeRadius (P.m lam N) (P.chit lam N) +
        (Nat.clog 2 N*P.m lam N)*P.m lam N*(2*(P.chi lam N)^2+lam) *
          (P.m lam N)^(c*(dmax N+1)) ≤ P.B lam N) :
    (totalFiniteConstruction46 P K sC H F G).Correct := by
  intro lam N hlam hN S hS i hi mu hmu
  have hPositive : 1 ≤ N := (Finset.mem_Icc.1 (hS hi)).1.trans (Finset.mem_Icc.1 (hS hi)).2
  have hn : ¬ (lam=0 ∨ N=0) := by omega
  have hN0 : N ≠ 0 := by omega
  have original := finiteConstruction46_correct P c hP K sC hK H hH F hF G hG hGuard hBudget
    lam N hlam hN S hS i hi mu hmu
  simp only [totalFiniteConstruction46,finiteConstruction46,construction46FiniteKGen,
    construction46FiniteDecode,if_neg hn,if_neg hN0]
  simp only [finiteConstruction46] at original
  convert original using 8
  apply congrArg (fun f : Str → Bool => PMF.map f _)
  funext sk
  have hDec (p : Prop) (a b : Decidable p) : @decide p a = @decide p b :=
    congrArg (fun d => @decide p d) (Subsingleton.elim a b)
  exact hDec _ _ _
end PPSLattice.FiniteCoins

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace PPSLattice.FiniteCoins

private def compactBase (a : C46Input) : ℕ := a.lam+Nat.clog 2 a.N+2

private theorem compactBase_ge (a : C46Input) : 2 ≤ compactBase a := by
  unfold compactBase
  omega

private theorem compactBase_pos (a : C46Input) : 0 < compactBase a := by
  have := compactBase_ge a
  omega

private theorem inputCode_compactBound (a : C46Input) : a.code.length ≤ compactBase a ^ 3 := by
  have hb : (encBin a.N).length ≤ Nat.clog 2 a.N+1 := by
    change a.N.bits.length ≤ Nat.clog 2 a.N+1
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    calc
      _ ≤ 2 ^ Nat.clog 2 a.N := Nat.le_pow_clog (by decide) a.N
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  have he : a.code.length ≤ 2*(compactBase a+2) := by
    simp only [C46Input.code,BeyondDS.tup_length_eq,encNat,List.length_append,List.length_replicate,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,compactBase]
    omega
  have hx := compactBase_ge a
  nlinarith [Nat.mul_le_mul (show 2 ≤ compactBase a from hx) (show 2 ≤ compactBase a from hx)]

private theorem sampler_support_power {ι : Type} {code : ι → Str} {law : ι → PMF Str}
    (h : PPTSampler code law) (base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a) (hcode : ∀ a, (code a).length ≤ base a^d) :
    ∃ b : ℕ, ∀ a, ∀ w ∈ (law a).support, w.length ≤ base a^b := by
  obtain ⟨p,hp⟩ := h.outputLength_le_polynomial
  let points := { x : ι × Str // x.2 ∈ (law x.1).support }
  obtain ⟨e,he⟩ := FinitePPSSize.uniformPowBound_of_polynomial (ι := points) p
    (fun x => (code x.val.1).length) (fun x => x.val.2.length) (fun x => base x.val.1) d
    (fun x => hbase x.val.1) (fun x => hcode x.val.1) (fun x => hp x.val.1 x.val.2 x.property)
  exact ⟨e,fun a w hw => he ⟨(a,w),hw⟩⟩

private theorem tupleWidth_le (b d : ℕ) (hb : 2 ≤ b) {first second : Str}
    (h₁ : first.length ≤ b^d) (h₂ : second.length ≤ b^d) :
    (BeyondDS.tup [first,second]).length ≤ b^(d+3) := by
  rw [BeyondDS.tup_length_eq]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,add_zero]
  have hpow : 1 ≤ b^d := one_le_pow₀ (by omega)
  have hEight : 8 ≤ b^3 := Nat.pow_le_pow_left hb 3
  rw [pow_add]
  have ht := Nat.mul_le_mul_left (b^d) hEight
  omega

private theorem compact_msk_length (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (hF : F.Efficient) (G : Garb) (hG : G.Efficient) (hb : G.IsBlindGarb) :
    ∃ b : ℕ, ∀ a : C46Input, ∀ msk ∈ ((construction46 P K sC H F G).mskgen a.lam a.N []).support,
      msk.length ≤ compactBase a^b :=
  sampler_support_power (pptSampler_construction46_mskgen P c hP K sC hK H F hF G hG hb)
    compactBase 3 compactBase_ge inputCode_compactBound

private theorem compact_crs_length (P : Params) (c : ℕ) (hP : P.Valid c) :
    ∃ b : ℕ, ∀ a : C46Input, ∀ crs ∈ (construction46FiniteGSetup P a.lam a.N).support,
      crs.length ≤ compactBase a^b := by
  obtain ⟨M,p,hM,he⟩ := pptSampler_construction46FiniteGSetup P c hP
  have h : PPTSampler C46Input.code (fun a => construction46FiniteGSetup P a.lam a.N) :=
    ⟨M,p,hM,fun a => he (a.lam,a.N)⟩
  exact sampler_support_power h compactBase 3 compactBase_ge inputCode_compactBound

private theorem compact_dim_lengths (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (hG : G.Efficient) (hb : G.IsBlindGarb) :
    (∃ b : ℕ, ∀ a : C46Input, c46InLen P a.lam a.N ≤ compactBase a^b) ∧
    (∃ b : ℕ, ∀ a : C46Input, c46L P sC G a.lam a.N ≤ compactBase a^b) := by
  obtain ⟨bi,hi⟩ := (construction46_dimension_codes_poly P c hP K sC hK).outputLength_le_pow_of_inputLength_le_pow
    compactBase 3 compactBase_ge inputCode_compactBound
  obtain ⟨bo,ho⟩ := (construction46_garbled_length_poly P c hP K sC hK G hG hb).outputLength_le_pow_of_inputLength_le_pow
    compactBase 3 compactBase_ge inputCode_compactBound
  refine ⟨⟨bi,?_⟩,⟨bo,?_⟩⟩
  · intro a
    have hLength : c46InLen P a.lam a.N ≤ (encNat (c46InLen P a.lam a.N)).length := by simp [encNat]
    have hf := BeyondDS.untup_field_length_le
      (BeyondDS.tup [encNat a.lam,encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N)),
        encNat (c46InLen P a.lam a.N),encNat (c46OutLen P a.lam a.N)]) 2
    simp only [BeyondDS.untup_tup_checked,List.getD_cons_succ,List.getD_cons_zero] at hf
    exact hLength.trans (hf.trans (hi a))
  · intro a
    exact (by simp [encNat] : c46L P sC G a.lam a.N ≤ (encNat (c46L P sC G a.lam a.N)).length).trans (ho a)

private theorem compact_garbled_key (G : Garb) (hG : G.Efficient) (d₁ d₂ : ℕ) :
    ∃ e : ℕ, ∀ a : C46Input, ∀ k x : Str,
      k.length ≤ compactBase a^d₁ → x.length ≤ compactBase a^d₂ →
      (G.inpGarb k x).length ≤ compactBase a^e := by
  let points := { z : C46Input × Str × Str //
    z.2.1.length ≤ compactBase z.1^d₁ ∧ z.2.2.length ≤ compactBase z.1^d₂ }
  let fmt (z : points) := BeyondDS.tup [z.val.2.1,z.val.2.2]
  let base (z : points) := compactBase z.val.1
  have hPoly : PolyTimeOn fmt (fun z => G.inpGarb z.val.2.1 z.val.2.2) := by
    obtain ⟨M,hM,he⟩ := hG.2.1
    exact ⟨M,hM,fun z => he (z.val.2.1,z.val.2.2)⟩
  have hBound (z : points) : (fmt z).length ≤ base z^(d₁+d₂+3) := by
    have h1 := z.property.1.trans (Nat.pow_le_pow_right (compactBase_pos z.val.1)
      (Nat.le_add_right d₁ d₂))
    have h2 := z.property.2.trans (Nat.pow_le_pow_right (compactBase_pos z.val.1)
      (Nat.le_add_left d₂ d₁))
    exact tupleWidth_le _ _ (compactBase_ge z.val.1) h1 h2
  obtain ⟨e,he⟩ := hPoly.outputLength_le_pow_of_inputLength_le_pow
    base (d₁+d₂+3) (fun z => compactBase_ge z.val.1) hBound
  exact ⟨e,fun a k x hk hx => he ⟨(a,k,x),hk,hx⟩⟩

private theorem garbled_matrix_width (q n m : ℕ) (mat : Matrix (Fin n) (Fin m) (ZMod q)) :
    (encMat q mat).length = n*m*Nat.clog 2 q := by
  simp only [encMat,encVec,List.length_flatten,List.map_ofFn,Function.comp_def,AvoidPlast.fixedBits,
    List.length_map,List.length_range,List.ofFn_const,List.sum_replicate,nsmul_eq_mul]
  simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

/-- The concrete finite realization satisfies full compactness. In particular, key length
does not grow with the encoded set: before input garbling, the homomorphic key has the same
fixed matrix shape for every set. -/
theorem totalFiniteConstruction46_fullyCompact (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (hFE : F.Efficient) (hF : F.IsSEPRF)
    (G : Garb) (hGE : G.Efficient) (hG : G.IsBlindGarb) :
    (totalFiniteConstruction46 P K sC H F G).FullyCompact := by
  obtain ⟨dC,hC⟩ := compact_crs_length P c hP
  obtain ⟨dM,hM⟩ := compact_msk_length P c hP K sC hK H F hFE G hGE hG
  obtain ⟨⟨dI,hI⟩,⟨dL,hL⟩⟩ := compact_dim_lengths P c hP K sC hK G hGE hG
  obtain ⟨dKey,hKey⟩ := compact_garbled_key G hGE dM dI
  let d := dC+dM+dI+dL+dKey+8
  refine ⟨d,?_⟩
  intro lam N hlam hN _ crs hCrs
  let a : C46Input := ⟨lam,N,hlam,hN⟩
  let b := compactBase a
  let L := c46L P sC G lam N
  have hb := compactBase_ge a
  have hPos := compactBase_pos a
  have hGrow {k : ℕ} (hk : k ≤ d) : b^k ≤ b^d := Nat.pow_le_pow_right hPos hk
  have hN0 : N ≠ 0 := by omega
  have hNot : ¬ (lam=0 ∨ N=0) := by omega
  have hCrs0 : crs ∈ (construction46FiniteGSetup P lam N).support := hCrs
  refine ⟨(hC a crs hCrs0).trans (hGrow (by dsimp [d]; omega)),?_⟩
  intro msk hMsk
  have hOrig : msk ∈ ((construction46 P K sC H F G).mskgen lam N []).support := by
    simpa only [totalFiniteConstruction46,finiteConstruction46,if_neg hNot,construction46] using hMsk
  have hMskB : msk.length ≤ b^dM := hM a msk hOrig
  have hLamB : lam ≤ b^(dL+1) := by
    have hl : lam ≤ b := by simp [b,compactBase,a]; omega
    exact hl.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hPos (by omega : 1 ≤ dL+1))
  have hLB : L ≤ b^(dL+1) := (hL a).trans (Nat.pow_le_pow_right hPos (by omega))
  have tupleBound (t T : Str) (ht : t.length = lam) (hT : T.length ≤ L) :
      (BeyondDS.tup [t,T]).length ≤ b^d :=
    (tupleWidth_le b (dL+1) hb (ht ▸ hLamB) (hT.trans hLB)).trans (hGrow (by dsimp [d]; omega))
  refine ⟨hMskB.trans (hGrow (by dsimp [d]; omega)),?_,?_,?_⟩
  · intro i _ ct hCt
    change ct ∈ ((if lam=0 ∨ N=0 then PMF.pure [] else
      (construction46 P K sC H F G).pkEnc lam N crs i) : PMF Str).support at hCt
    rw [if_neg hNot] at hCt
    simp only [construction46,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hCt
    obtain ⟨t,ht,T,hT,rfl⟩ := hCt
    have h₁ : t.length = lam := by
      obtain ⟨coins,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
      exact List.length_ofFn
    have h₂ : T.length = L := by
      obtain ⟨coins,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
      exact List.length_ofFn
    exact tupleBound t T h₁ h₂.le
  · intro i _ mu _ ct hCt
    simp only [construction46,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hOrig
    obtain ⟨key,hKeySupport,gk,_,rfl⟩ := hOrig
    change ct ∈ (construction46FiniteSkEnc P K F G (lam,N,crs,BeyondDS.tup [key,gk],i,mu)).support at hCt
    simp only [construction46FiniteSkEnc,construction46SkEncFromHardwire,PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ] at hCt
    obtain ⟨_,_,garbled,_,t,ht,rfl⟩ := hCt
    have htL : t.length = lam := by
      obtain ⟨coins,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
      exact List.length_ofFn
    have hLpos : 1 ≤ L := construction46_garbled_width_pos P c hP K sC hK G hG lam N hlam hN
    have hT : (xorStr (F.eval key t) garbled).length ≤ L := by
      rw [xorStr,List.length_zipWith,hF.1 lam L hlam hLpos key hKeySupport t htL]
      exact Nat.min_le_left _ _
    exact tupleBound t (xorStr (F.eval key t) garbled) htL hT
  · intro S _ sk hSk
    let q := P.q lam N
    let n := P.n lam N
    let m := P.m lam N
    let A := decMat q n (Nat.clog 2 N*m) crs
    let AS := H.evalF q n m (Nat.clog 2 N) A (memCircuit N S)
    let keys := BeyondDS.untup msk
    let key := keys.getD 0 []
    let gk := keys.getD 1 []
    change sk ∈ (construction46FiniteKGen P K sC H F G (lam,N,crs,msk,S)).support at hSk
    simp only [construction46FiniteKGen,if_neg hN0,construction46,PMF.mem_support_pure_iff] at hSk
    change sk = BeyondDS.tup [key,G.inpGarb gk (encMat q AS)] at hSk
    rw [hSk]
    have hk : key.length ≤ b^dM := (BeyondDS.untup_field_length_le msk 0).trans hMskB
    have hgk : gk.length ≤ b^dM := (BeyondDS.untup_field_length_le msk 1).trans hMskB
    have hX : (encMat q AS).length ≤ b^dI := by
      rw [garbled_matrix_width]
      exact hI a
    have hGK := hKey a gk (encMat q AS) hgk hX
    have hK₁ := hk.trans (Nat.pow_le_pow_right hPos (Nat.le_add_right dM dKey))
    have hK₂ := hGK.trans (Nat.pow_le_pow_right hPos (Nat.le_add_left dKey dM))
    exact (tupleWidth_le b (dM+dKey) hb hK₁ hK₂).trans (hGrow (by dsimp [d]; omega))

end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins
private theorem support_uniform_length (k : ℕ) {w : Str} (h : w ∈ (AvgPHETH.uniformDist k).support) :
    w.length = k := by
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact List.length_ofFn
theorem finiteConstruction46_skEnc_shape (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs msk : Str) (i : ℕ) (mu ct : Str)
    (h : ct ∈ ((finiteConstruction46 P K sC H F G).skEnc lam N crs msk i mu).support) :
    ∃ t T : Str, t.length = lam ∧ ct = BeyondDS.tup [t,T] := by
  simp only [finiteConstruction46,construction46FiniteSkEnc,construction46SkEncFromHardwire,
    PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
  obtain ⟨_,_,_,_,t,ht,rfl⟩ := h
  exact ⟨t,_,support_uniform_length _ ht,rfl⟩
end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins

theorem _root_.solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hHE : H.Efficient) (hHV : H.Valid c)
    (F : SEPRF) (hFE : F.Efficient) (hFV : F.IsSEPRF)
    (G : Garb) (hGE : G.Efficient) (hGV : G.IsBlindGarb)
    (hGuard : ∀ lam N, 1 ≤ lam → 1 ≤ N → 4*P.B lam N+3 < P.q lam N)
    (hBudget : ∀ lam N, 1 ≤ lam → 1 ≤ N →
      smudgeRadius (P.m lam N) (P.chit lam N) +
        (Nat.clog 2 N*P.m lam N)*P.m lam N*(2*(P.chi lam N)^2+lam) *
          (P.m lam N)^(c*(dmax N+1)) ≤ P.B lam N) :
    (rawCipherRecode (totalFiniteConstruction46 P K sC H F G)).Efficient ∧
      (rawCipherRecode (totalFiniteConstruction46 P K sC H F G)).Correct ∧
      (rawCipherRecode (totalFiniteConstruction46 P K sC H F G)).FullyCompact ∧
      (rawCipherRecode (totalFiniteConstruction46 P K sC H F G)).PkUniform := by
  let S := totalFiniteConstruction46 P K sC H F G
  have e := totalFiniteConstruction46_efficient P c hP K sC hK H hHE F hFE G hGE hGV
  have t := totalFiniteConstruction46_correct P c hP K sC hK H hHV F hFV G hGV hGuard hBudget
  have f := totalFiniteConstruction46_fullyCompact P c hP K sC hK H F hFE hFV G hGE hGV
  have hShape : ∀ lam N crs msk i mu, ∀ ct ∈ (S.skEnc lam N crs msk i mu).support,
      ∃ t T : Str, t.length = lam ∧ ct = BeyondDS.tup [t,T] := by
    exact finiteConstruction46_skEnc_shape P K sC H F G
  have hPK :
      ∃ L : ℕ → ℕ → ℕ, ∀ lam N, 1 ≤ lam → 1 ≤ N →
        ∀ crs ∈ (S.gsetup lam N).support, ∀ i ∈ Finset.Icc 1 N,
          S.pkEnc lam N crs i = (AvgPHETH.uniformDist lam).bind
            (fun t => (AvgPHETH.uniformDist (L lam N)).map (fun T => BeyondDS.tup [t,T])) := by
    refine ⟨c46L P sC G,?_⟩
    intro lam N hlam hN crs hCrs i hi
    have hPos : ¬ (lam=0 ∨ N=0) := by omega
    simp only [S,totalFiniteConstruction46,finiteConstruction46,if_neg hPos,construction46]
  obtain ⟨he,hf,ht,hpk,_,_⟩ := rawCipherRecode_properties S
  exact ⟨he e,ht hShape t,hf f,hpk hPK⟩

end PPSLattice.FiniteCoins

