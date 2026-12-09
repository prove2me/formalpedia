-- Prove2me | solution 1 for PPSLattice.pps_seprf_endpoint_negligible
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:55:48.291111+00:00
-- url     : https://prove2.me/submissions/b57a9c36-e2eb-4c5f-baad-e8bbada392a4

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
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_92.hex_4a.Def_PPSLattice_ppsGame
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Theorems.hex_d3.hex_79.Thm_PPSLattice_FiniteCoins_construction46FiniteSkEnc_eventApprox
import Theorems.hex_5b.hex_94.Thm_PPSLattice_FiniteCoins_pmf_acceptance_coins_modulo_le
import Definitions.hex_47.hex_eb.Def_PPSLattice_PPS_Correct
import Definitions.hex_79.hex_94.Def_PPSLattice_HomEval_Valid
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF
import Theorems.hex_57.hex_46.Thm_PPSLattice_FiniteCoins_finiteSmudging_properties
import Theorems.hex_f7.hex_9d.Thm_PPSLattice_FiniteCoins_finiteGuardTag_properties
import Theorems.hex_fc.hex_4b.Thm_PPSLattice_FiniteCoins_construction46_decode_guarded
import Theorems.hex_9b.hex_15.Thm_PPSLattice_memCircuit_eval_encvec
import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_b6.hex_8a.Def_PPSLattice_NativeReactivePPS
import Definitions.hex_e8.hex_49.Def_PPSLattice_ReactiveTapePPS
import Definitions.hex_dd.hex_4f.Def_PPSLattice_decSet
import Definitions.hex_ae.hex_34.Def_PPSLattice_FigCompilerValid
import Theorems.hex_30.hex_54.Thm_PPSLattice_pps_seprf_transition_of_native_replay

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000


section FILE_ActualFiniteCore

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
end PPSLattice.FiniteCoins

end FILE_ActualFiniteCore

section FILE_DimensionAndEventBounds

namespace PPSLattice

private theorem decBin_lt_two_pow_length (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length + 1)
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private theorem clog_le_encBin_length (x : ℕ) : Nat.clog 2 x ≤ (encBin x).length := by
  apply Nat.clog_le_of_le_pow
  simpa only [decBin_encBin_checked] using (decBin_lt_two_pow_length (encBin x)).le

private theorem encBin_length_le_of_lt_pow (x width : ℕ) (h : x < 2 ^ width) :
    (encBin x).length ≤ width := by
  induction x using Nat.binaryRec' generalizing width with
  | zero => simp [encBin]
  | bit b x hb ih =>
    cases width with
    | zero =>
      have hz : x = 0 := by
        rw [Nat.bit_val] at h
        omega
      have he : b = true := hb hz
      subst x
      subst b
      norm_num [Nat.bit] at h
    | succ width =>
      have hx : x < 2 ^ width := by
        rw [Nat.bit_val, pow_succ] at h
        omega
      have hlen := ih width hx
      change (Nat.bit b x).bits.length ≤ _
      rw [Nat.bits_append_bit x b hb, List.length_cons]
      exact Nat.succ_le_succ hlen

private theorem adversary_supported_population_size (A : RestrictedDec.Adversary)
    (lam : ℕ) (r : Str × Str) (hr : r ∈ (A.activate lam [] (BeyondDS.tup [])).support) :
    (encBin (decBin ((BeyondDS.untup r.2).getD 0 []))).length ≤ A.p.eval lam := by
  have hm : r.2.length ≤ A.p.eval lam := by
    rw [RestrictedDec.Adversary.activate,PMF.support_map] at hr
    obtain ⟨coins,_,rfl⟩ := hr
    simp only [List.length_take]
    exact min_le_left _ _
  have hl := BeyondDS.untup_field_length_le r.2 0
  exact (encBin_length_le_of_lt_pow _ _ (decBin_lt_two_pow_length _)).trans (hl.trans hm)

/-- The number of field coordinates in the Figure 1 output is bounded by
one polynomial on every population that a given adversary can choose. -/
theorem pps_field_and_dimension_polynomial (P : Params) (c : ℕ) (hP : P.Valid c)
    (A : RestrictedDec.Adversary) :
    ∃ p : Polynomial ℕ, ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      1 ≤ N → Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ p.eval lam ∧
        P.n lam N ≤ p.eval lam ∧ P.m lam N ≤ p.eval lam := by
  obtain ⟨expN,hNum⟩ := hP.2.1
  let code (a : ℕ × ℕ) := BeyondDS.tup [encNat a.1,encBin a.2]
  let base (a : ℕ × ℕ) := a.1+(encBin a.2).length+3
  have hQ : PolyTimeOn code (fun a => encBin (P.q a.1 a.2)) := hP.2.2.1 P.q (by simp)
  have hbase (a : ℕ × ℕ) : 2 ≤ base a := by dsimp [base]; omega
  have hCode (a : ℕ × ℕ) : (code a).length ≤ (base a)^2 := by
    have he : (code a).length = 2*base a := by
      unfold code base
      rw [BeyondDS.tup_length_eq]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
        List.length_nil,add_zero,encNat,List.length_append,List.length_replicate]
      omega
    rw [he,pow_two]
    exact Nat.mul_le_mul_right _ (hbase a)
  obtain ⟨expQ,hMod⟩ := hQ.outputLength_le_pow_of_inputLength_le_pow base 2 hbase hCode
  let exp := expN+expQ+1
  let polynomial := (X + A.p + C 3 : Polynomial ℕ)^(exp+2)
  refine ⟨polynomial, ?_⟩
  intro lam r hr
  dsimp only
  let N := decBin ((BeyondDS.untup r.2).getD 0 [])
  intro hN
  let b := lam + A.p.eval lam + 3
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hEnc : (encBin N).length ≤ A.p.eval lam := adversary_supported_population_size A lam r hr
  have hClog := (clog_le_encBin_length N).trans hEnc
  have hL : lam ≤ b := by dsimp [b]; omega
  have hC : Nat.clog 2 N ≤ b := by dsimp [b]; omega
  have hBase : base (lam,N) ≤ b := by dsimp [base,b]; omega
  have hq : Nat.clog 2 (P.q lam N) ≤ b^expQ :=
    ((clog_le_encBin_length _).trans (hMod (lam,N))).trans (Nat.pow_le_pow_left hBase _)
  have hn : P.n lam N ≤ b^expN :=
    (hNum lam N hN).1.trans (Nat.pow_le_pow_left (by dsimp [b]; omega) _)
  have hFirst : Nat.clog 2 N * P.m lam N ≤ b^exp := by
    calc
      _ ≤ b * (b^expN * b^expQ) := Nat.mul_le_mul hC (Nat.mul_le_mul hn hq)
      _ = _ := by dsimp [exp]; rw [pow_succ,pow_add,mul_comm]
  have hSecond : P.n lam N * lam ≤ b^exp := by
    refine (Nat.mul_le_mul hn hL).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega)
  have hThird : lam ≤ b^exp := hL.trans (by
    conv_lhs => rw [← pow_one b]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega))
  have hThree : 3 ≤ b^2 := by calc
    3 ≤ 2^2 := by decide
    _ ≤ b^2 := Nat.pow_le_pow_left hb _
  simp only [polynomial,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  change Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ b^(exp+2) ∧
    P.n lam N ≤ b^(exp+2) ∧ P.m lam N ≤ b^(exp+2)
  constructor
  · calc
      _ ≤ b^exp + b^exp + b^exp := Nat.add_le_add (Nat.add_le_add hFirst hSecond) hThird
      _ = b^exp * 3 := by ring
      _ ≤ b^exp * b^2 := Nat.mul_le_mul_left _ hThree
      _ = _ := (pow_add _ _ _).symm
  · constructor
    · exact hn.trans (Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega))
    · refine (Nat.mul_le_mul hn hq).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega)

theorem pps_output_field_count_polynomial (P : Params) (c : ℕ) (hP : P.Valid c)
    (A : RestrictedDec.Adversary) :
    ∃ p : Polynomial ℕ, ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      1 ≤ N → Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ p.eval lam := by
  obtain ⟨p,h⟩ := pps_field_and_dimension_polynomial P c hP A
  exact ⟨p,fun lam r hr hN => (h lam r hr hN).1⟩

end PPSLattice

open Filter Asymptotics
open scoped Topology
set_option autoImplicit false

namespace PPSLattice

theorem polynomial_eval_le_monomial (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range 1]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by simpa [Finset.mem_range] using hi))

/-- Polynomially many trials of a probability at most `2⁻λ` incur negligible loss. -/
theorem polynomial_times_inverse_pow_two_negligible (p : Polynomial ℕ) :
    NoisyOWMPC.Negligible (fun lam => ((p.eval lam : ℕ) : ℝ) * ((2 : ℝ) ^ lam)⁻¹) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro c hc
  let d := p.natDegree
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLittle := isLittleO_rpow_exp_pos_mul_atTop ((d : ℝ) + c) hlog
  have hScaled := hLittle.const_mul_left ((p.eval 1 : ℕ) : ℝ)
  have he := hScaled.eventuallyLE.filter_mono tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have hl1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlpos : (0 : ℝ) < lam := by exact_mod_cast (Nat.zero_lt_of_lt hl1)
  have hExp : Real.exp (Real.log 2 * (lam : ℝ)) = (2 : ℝ) ^ lam := by
    simpa only [Real.rpow_natCast] using (Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)
      (lam : ℝ)).symm
  have h := hN lam (le_trans (le_max_left _ _) hlam)
  change ‖((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ ((d : ℝ) + c)‖ ≤
    ‖Real.exp (Real.log 2 * (lam : ℝ))‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    hExp, Real.rpow_add hlpos, Real.rpow_natCast, ← mul_assoc] at h
  have hPower : 0 < (lam : ℝ) ^ c := Real.rpow_pos_of_pos hlpos c
  have hTwo : 0 < (2 : ℝ) ^ lam := by positivity
  rw [Real.rpow_neg hlpos.le, ← one_div]
  apply (le_div_iff₀ hPower).mpr
  change (((p.eval lam : ℕ) : ℝ) * ((2 : ℝ)^lam)⁻¹) * (lam : ℝ)^c ≤ 1
  rw [mul_right_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hTwo).mpr
  have hp : ((p.eval lam : ℕ) : ℝ) ≤ ((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ d := by
    exact_mod_cast polynomial_eval_le_monomial p lam hl1
  simpa using (mul_le_mul_of_nonneg_right hp hPower.le).trans h

/-- The valid-parameter guard estimate is negligible uniformly over an adaptively
chosen nonzero population size. -/
theorem validParams_guard_rate_negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (population : ℕ → ℕ) (hPop : ∀ l, 1 ≤ population l) :
    NoisyOWMPC.Negligible (fun lam =>
      (lam : ℝ) * (4 * P.B lam (population lam) + 2) / P.q lam (population lam)) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro exponent hexp
  let k := ⌈exponent⌉₊
  have hk : exponent ≤ (k : ℝ) := Nat.le_ceil exponent
  obtain ⟨N,hN⟩ := hP.2.2.2.2 k
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have h1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have h1R : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have hpos : (0 : ℝ) < lam := by linarith
  have hq : (0 : ℝ) < P.q lam (population lam) := by
    exact_mod_cast (hP.1 lam (population lam) (hPop lam)).1.pos
  have hp : (0 : ℝ) < (lam : ℝ) ^ exponent := Real.rpow_pos_of_pos hpos exponent
  have hb := hN lam ((le_max_left _ _).trans hlam) (population lam) (hPop lam)
  have hex : (lam : ℝ) ^ exponent ≤ (lam : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1R hk
  rw [Real.rpow_neg hpos.le, ← one_div]
  apply (le_div_iff₀ hp).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hq).mpr
  rw [one_mul]
  calc
    _ ≤ ((lam : ℝ) * (4 * P.B lam (population lam) + 2)) * (lam : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    _ ≤ _ := by
      calc
        _ = (lam : ℝ)^k * lam * (4 * P.B lam (population lam) + 2) := by ring
        _ ≤ _ := hb

end PPSLattice

open QAlgorithms.Complexity
open scoped ENNReal
namespace PPSLattice
namespace EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩

theorem symm {α : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε) :
    EventApprox q p ε := fun S => (h S).symm

theorem trans {α : Type} {p q r : PMF α} {ε δ : ℝ≥0∞}
    (h₁ : EventApprox p q ε) (h₂ : EventApprox q r δ) :
    EventApprox p r (ε+δ) := by
  intro S
  constructor
  · calc
      _ ≤ q.toOuterMeasure S+ε := (h₁ S).1
      _ ≤ r.toOuterMeasure S+δ+ε := add_le_add (h₂ S).1 le_rfl
      _ = _ := by ac_rfl
  · calc
      _ ≤ q.toOuterMeasure S+δ := (h₂ S).2
      _ ≤ p.toOuterMeasure S+ε+δ := add_le_add (h₁ S).2 le_rfl
      _ = _ := by rw [add_assoc]

theorem map {α β : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε)
    (f : α → β) : EventApprox (p.map f) (q.map f) ε := by
  intro S
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' S)

private theorem pmf_event_finite {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

/-- Convert an absolute error bound on real event probabilities to an additive
bound on the mission's ENNReal-valued events. -/
theorem ofReal_error {α : Type} {p q : PMF α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ S, |(p.toOuterMeasure S).toReal - (q.toOuterMeasure S).toReal| ≤ ε) :
    EventApprox p q (ENNReal.ofReal ε) := by
  intro S
  have hp := pmf_event_finite p S
  have hq := pmf_event_finite q S
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h S)
  constructor
  · apply (ENNReal.toReal_le_toReal hp (ENNReal.add_ne_top.mpr ⟨hq,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith
  · apply (ENNReal.toReal_le_toReal hq (ENNReal.add_ne_top.mpr ⟨hp,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith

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

/-- Sequential sampling adds the error in the input and the uniform error
of the conditional kernel. -/
theorem bind {α β : Type} {p q : PMF α} {f g : α → PMF β} {ε δ : ℝ≥0∞}
    (hpq : EventApprox p q ε) (hfg : ∀ x, EventApprox (f x) (g x) δ) :
    EventApprox (p.bind f) (q.bind g) (ε+δ) :=
  (hpq.bind_input f).trans (bind_kernel q hfg)

/-- Replacing a scalar distribution with an event approximation incurs at
most a linear loss for the mission's actual independent-vector law. -/
theorem iidVec_bound {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (n : ℕ) :
    EventApprox (PPSLattice.iidVec p n) (PPSLattice.iidVec q n) ((n : ℝ≥0∞)*ε) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    have htail (a : α) : EventApprox
        ((PPSLattice.iidVec p n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((PPSLattice.iidVec q n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((n : ℝ≥0∞)*ε) :=
      EventApprox.map ih (Fin.cons (α:=fun _ : Fin (n+1) => α) a)
    simpa only [PPSLattice.iidVec, Nat.cast_succ, add_mul, one_mul, add_comm ε]
      using EventApprox.bind h htail
end EventApprox
end PPSLattice


open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

end FILE_DimensionAndEventBounds

section FILE_FiniteApprox

namespace PPSLattice.FiniteCoins

noncomputable def coinError (lam : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1/(2:ℝ)^lam)

theorem EventApprox.weaken_here {α : Type} {p q : PMF α} {a b : ℝ≥0∞}
    (h : EventApprox p q a) (hε : a ≤ b) : EventApprox p q b :=
  fun S => ⟨(h S).1.trans (add_le_add_right hε _),(h S).2.trans (add_le_add_right hε _)⟩

private theorem boolEventMap {α : Type} (p : PMF α) (S : Set α) [DecidablePred (· ∈ S)] :
    (p.map (fun a => decide (a ∈ S))) true = p.toOuterMeasure S := by
  rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  congr 1
  ext a
  simp

theorem unifOr_range_eq_finMap (d : ℕ) [NeZero d] :
    MinSumClust.unifOr (Finset.range d) 0 =
      (PMF.uniformOfFintype (Fin d)).map Fin.val := by
  classical
  have hd : (Finset.range d).Nonempty := ⟨0,Finset.mem_range.mpr (NeZero.pos d)⟩
  rw [MinSumClust.unifOr,dif_pos hd]
  ext x
  rw [PMF.uniformOfFinset_apply,PMF.map_apply,tsum_fintype]
  by_cases hx : x < d
  · rw [Finset.sum_eq_single (⟨x,hx⟩ : Fin d)]
    · simp [hx,PMF.uniformOfFintype_apply]
    · intro a _ hne
      have hne' : x ≠ a.val := fun e => hne (Fin.ext e.symm)
      simp [hne']
    · simp
  · simp only [Finset.mem_range,hx,if_false]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have he : x ≠ r.val := fun he => hx (he ▸ r.isLt)
    simp [he]

theorem finiteNatural_approx_raw (d lam : ℕ) [NeZero d] :
    EventApprox ((AvgPHETH.uniformDist (Nat.clog 2 d+lam)).map (fun w => decBin w%d))
      (MinSumClust.unifOr (Finset.range d) 0) (coinError lam) := by
  classical
  unfold coinError
  rw [unifOr_range_eq_finMap]
  apply EventApprox.ofReal_error (by positivity)
  intro S
  rw [← boolEventMap _ S,← boolEventMap _ S,PMF.map_comp,PMF.map_comp]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Function.comp_def,Fin.val_mk]
    using pmf_acceptance_coins_modulo_le d lam (fun a => decide (a.val ∈ S))
private theorem supportedBindCongr {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [show p a = 0 by simpa [PMF.mem_support_iff] using ha,zero_mul,zero_mul]

/-- Statistical comparison of kernels only needs agreement where the current law can sample. -/
theorem eventApprox_bind_kernel_support {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ a ∈ p.support, EventApprox (f a) (g a) ε) :
    EventApprox (p.bind f) (p.bind g) ε := by
  classical
  let g' (a : α) := if a ∈ p.support then g a else f a
  have he : p.bind g' = p.bind g := supportedBindCongr _ _ _ (fun a ha => by simp only [g',if_pos ha])
  rw [← he]
  apply EventApprox.bind_kernel
  intro a
  by_cases ha : a ∈ p.support
  · simpa only [g',if_pos ha] using h a ha
  · simpa only [g',if_neg ha] using EventApprox.refl (f a) ε

private theorem eventApprox_bind_support {α β : Type} {p q : PMF α} {f g : α → PMF β}
    {δ ε : ℝ≥0∞} (hpq : EventApprox p q δ) (h : ∀ a ∈ q.support, EventApprox (f a) (g a) ε) :
    EventApprox (p.bind f) (q.bind g) (δ+ε) :=
  (hpq.bind_input f).trans (eventApprox_bind_kernel_support q h)

/-- The continuation compares the sampled encryption law once per activation and leaves key
generation exact. -/
theorem finiteCRS_eventApprox (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (hN : 1 ≤ N) :
    EventApprox (construction46FiniteGSetup P lam N) ((construction46 P K sC H F G).gsetup lam N)
      ((↑(P.n lam N*(Nat.clog 2 N*P.m lam N)) : ℝ≥0∞)*coinError lam) := by
  let q := P.q lam N
  let n := P.n lam N
  let d := Nat.clog 2 N*P.m lam N
  let : NeZero q := ⟨(hP.1 lam N hN).1.ne_zero⟩
  have hU : EventApprox
      (((AvgPHETH.uniformDist (Nat.clog 2 q+lam)).map (fun w => decBin w%q)).map (fun z : ℕ => (z : ZMod q)))
      (uniformZq q) (coinError lam) := (finiteNatural_approx_raw q lam).map _
  have hc := (((hU.iidVec_bound d).iidVec_bound n).map Matrix.of).map (encMat q)
  have hN0 : N ≠ 0 := by omega
  change EventApprox (construction46FiniteGSetup P lam N)
    ((construction46 P K sC H F G).gsetup lam N) ((↑(n*d) : ℝ≥0∞)*coinError lam)
  unfold construction46FiniteGSetup
  rw [if_neg hN0]
  simpa only [finiteMatrix,uniformMat,construction46,PMF.map_comp,Function.comp_def,Nat.cast_mul,mul_assoc]
    using hc

end PPSLattice.FiniteCoins

end FILE_FiniteApprox

section FILE_EventBounds
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice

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

theorem bind_true_mono {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (h : ∀ a, f a true ≤ g a true) : (p.bind f) true ≤ (p.bind g) true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro a
  gcongr
  exact h a

/-- Aborting on an event can reduce acceptance by at most its probability plus the
uniform difference in the trials that continue. -/
theorem bind_abort_true_le {α : Type} (p : PMF α) (bad : α → Bool)
    (f g : α → PMF Bool) (ε : ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤
      (p.bind fun a => if bad a then PMF.pure false else g a) true + ε + (p.map bad) true := by
  let error (a : α) : ℝ≥0∞ := ε + if bad a then 1 else 0
  have h1 : ∀ a, f a true ≤ (if bad a then PMF.pure false else g a) true + error a := by
    intro a
    cases hb : bad a
    · simpa [hb,error] using h a
    · simpa [hb,error] using ((f a).coe_le_one true).trans
        (show (1 : ℝ≥0∞) ≤ ε + 1 from le_add_self)
  have hs : (∑' a, p a * (if bad a then (1 : ℝ≥0∞) else 0)) = (p.map bad) true := by
    rw [PMF.map_apply]
    apply tsum_congr
    intro a
    cases bad a <;> simp
  have hsum : (∑' a, p a * error a) = ε + (p.map bad) true := by
    simp only [error,mul_add,ENNReal.tsum_add, ENNReal.tsum_mul_right,p.tsum_coe,one_mul,hs]
  rw [add_assoc, ← hsum]
  exact bind_true_le_add_average p f _ error h1

end PPSLattice
end FILE_EventBounds

section FILE_KeySemantics

namespace PPSLattice

theorem key_bind_eq_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha,zero_mul,zero_mul]

theorem construction46_skEnc_eq_garbLaw (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs key gk : Str) (i : ℕ) (mu : Str) :
    (construction46 P K sC H F G).skEnc lam N crs (BeyondDS.tup [key,gk]) i mu =
      (ppsGarbCipherLaw P K G lam N crs gk i mu).bind fun garbled =>
        (AvgPHETH.uniformDist lam).map fun t => BeyondDS.tup [t, xorStr (F.eval key t) garbled] := by
  simp only [construction46, ppsGarbCipherLaw, PMF.bind_bind,
    BeyondDS.untup_tup_checked, List.getD_cons_zero, List.getD_cons_succ]

private theorem construction46_key_fixed_eq (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs gk key : Str) (S : Finset ℕ) :
    (construction46 P K sC H F G).kgen lam N crs (BeyondDS.tup [key,gk]) S =
      ppsFixedKeyOutput P H G lam N crs gk key S := by
  simp only [construction46,ppsFixedKeyOutput,BeyondDS.untup_tup_checked,List.getD_cons_zero,
    List.getD_cons_succ]

/-- Making the original final key-generation kernel explicit leaves the
nonce-abort continuation unchanged. -/
theorem runMiddleHybrid_fixedKey_eq_abort (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (lam N istar : ℕ) (crs gk key nonce : Str) (payload : Bool) :
    ∀ (fuel : ℕ) (state input : Str),
      ppsRunAbortQuery (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [key,gk])
        istar payload (fun ct => decide (ciphertextNonce ct = nonce)) fuel state input =
      runMiddleHybrid (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [key,gk])
        istar payload nonce (ppsFixedKeyOutput P H G lam N crs gk key) fuel state input := by
  intro fuel
  induction fuel with
  | zero =>
    intro state input
    rfl
  | succ fuel ih =>
    intro state input
    unfold runMiddleHybrid
    rw [ppsRunAbortQuery,ppsRunAbortQuery]
    congr 1
    funext r
    cases decPMove r.2 with
    | guess b => rfl
    | setS S =>
      by_cases valid :
          S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos valid,construction46_key_fixed_eq]
      · simp only [if_neg valid]
    | query i mu =>
      by_cases valid : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos valid]
        congr 1
        funext ct
        by_cases cut : decide (ciphertextNonce ct = nonce) = true
        · simp only [if_pos cut]
        · simp only [if_neg cut]
          exact ih r.1 ct
      · simp only [if_neg valid]
        exact ih r.1 []

end PPSLattice

end FILE_KeySemantics

section FILE_GarbCipherSupport

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace PPSLattice

private theorem length_encElems_checked (q lam base : ℕ) (r : List ℕ) (xs : List (ZMod q)) :
    (encElems q lam base r xs).length = xs.length * (Nat.clog 2 q + lam) := by
  have generic {α : Type} (xs : List α) (f : ℕ → α → Str) (n : ℕ) (hf : ∀ i a, (f i a).length = n) :
      (xs.mapIdx f).flatten.length = xs.length * n := by
    induction xs generalizing f with
    | nil => simp
    | cons x xs ih =>
      rw [List.mapIdx_cons,List.flatten_cons,List.length_append,hf,ih _ (fun i a => hf _ _),
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold encElems
  exact generic _ _ _ (fun _ _ => by simp [AvoidPlast.fixedBits])

/-- Exact width of the intended Figure 1 output for every hardwired tuple,
encoding randomness, and input word. -/
theorem figOut_width_exact (q n m N lam : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * m)) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N*m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (b : Str) :
    (figOut q n m N lam A s e P et tg i mu r b).length =
      (Nat.clog 2 N*m+n*lam+lam)*(Nat.clog 2 q+lam)+lam := by
  rw [figOut_eq_pre_append_dynamic]
  simp only [figPreOut,figDynamicOut,List.length_append,length_encElems_checked,List.length_ofFn]
  ring

private theorem iidVec_support_coordinate {α : Type} (law : PMF α) (n : ℕ)
    (x : Fin n → α) (hx : x ∈ (iidVec law n).support) (i : Fin n) : x i ∈ law.support := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [iidVec,PMF.mem_support_bind_iff] at hx
    obtain ⟨a,ha,hm⟩ := hx
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using ha
    · simpa only [Fin.cons_succ] using ih t ht j

/-- Every garbled circuit drawn for an allowed query has exactly the public
ciphertext garbling width. This certifies the XOR substitution used in Hybrid 3. -/
theorem ppsGarbCipherLaw_support_length (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (hG : G.IsBlindGarb) (lam N : ℕ) (hl : 1 ≤ lam)
    (crs gk : Str) (i : ℕ) (mu : Str) (hi : i ∈ Finset.Icc 1 N) (hmu : mu.length = lam)
    (hgk : gk ∈ (G.setup lam (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N)).support)
    (garbled : Str) (hGar : garbled ∈ (ppsGarbCipherLaw P K G lam N crs gk i mu).support) :
    garbled.length = c46L P sC G lam N := by
  have hN := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  obtain ⟨hq,hn,_⟩ := hP.1 lam N hN
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let count := a+n*lam+lam
  let b := 2^(Nat.clog 2 q+lam)/q
  have hb : 0 < b := Nat.div_pos ((Nat.le_pow_clog (by decide) q).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) hq.pos
  have hs := figCompilerValid_size_pos K sC hK lam N n q hl hN hq
  have hlog : 0 < Nat.clog 2 q := Nat.clog_pos (by decide) hq.one_lt
  have hm : 0 < m := Nat.mul_pos (by omega : 0 < P.n lam N) hlog
  have hWidth : 1 ≤ c46InLen P lam N := by
    unfold c46InLen
    exact Nat.mul_pos (Nat.mul_pos (by omega : 0 < P.n lam N) hm) hlog
  unfold ppsGarbCipherLaw at hGar
  simp only [PMF.mem_support_bind_iff] at hGar
  obtain ⟨s,_,e,_,Pm,_,et,_,tg,_,coins,hcoins,hCt⟩ := hGar
  have hcoins' : ∀ y ∈ (List.ofFn coins), y < b := by
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    have hj := iidVec_support_coordinate _ count coins hcoins j
    change coins j ∈ (MinSumClust.unifOr (Finset.range b) 0).support at hj
    have hRange : (Finset.range b).Nonempty := ⟨0,Finset.mem_range.mpr hb⟩
    rw [MinSumClust.unifOr,dif_pos hRange,PMF.support_uniformOfFinset] at hj
    exact Finset.mem_range.mp hj
  let A := decMat q n a crs
  let C := K (figCode lam N n q A s e Pm et tg i mu (List.ofFn coins))
  obtain ⟨hSize,hEval⟩ := hK.2.2 lam N n q hq A s e Pm et tg i mu (List.ofFn coins)
    hi hmu (List.length_ofFn) hcoins'
  let x : Str := List.replicate (c46InLen P lam N) false
  have hEquation := hEval x (by simp [x,c46InLen,n,q,Params.m])
  have hOut : C.outs.length = c46OutLen P lam N := by
    have h := congrArg List.length hEquation
    have hh : C.outs.length = (figOut q n m N lam A s e Pm et tg i mu (List.ofFn coins) x).length := by
      simpa only [C,RestrictedDec.Circuit.eval,List.length_map,m,Params.m,n,q] using h
    exact hh.trans (figOut_width_exact q n m N lam A s e Pm et tg i mu (List.ofFn coins) x)
  have hGarb := hG.1 lam (sC lam N n q) (c46InLen P lam N) hl hs hWidth gk hgk C hSize garbled hCt
  rw [hOut] at hGarb
  exact hGarb

end PPSLattice

end FILE_GarbCipherSupport

section FILE_ApproxSupport

namespace PPSLattice

theorem eventApprox_bind_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (ε : ℝ≥0∞) (h : ∀ a ∈ p.support, EventApprox (f a) (g a) ε) :
    EventApprox (p.bind f) (p.bind g) ε := by
  classical
  let onSupport (a : α) := if a ∈ p.support then f a else g a
  have hEq : p.bind f = p.bind onSupport := key_bind_eq_on_support _ _ _ fun a ha => if_pos ha |>.symm
  rw [hEq]
  apply EventApprox.bind_kernel
  intro a
  by_cases ha : a ∈ p.support
  · simpa only [onSupport,if_pos ha] using h a ha
  · simpa only [onSupport,if_neg ha] using EventApprox.refl (g a) ε

end PPSLattice

end FILE_ApproxSupport

section FILE_ReplayCodecLaws

namespace PPSLattice
theorem seprfFairLength {n : ℕ} {word : Str} (h : word ∈ (AvgPHETH.uniformDist n).support) :
    word.length=n := uniformDist_support_length n h
theorem uniformDist_take (k n : ℕ) (h : k ≤ n) :
    (AvgPHETH.uniformDist n).map (fun w => w.take k) = AvgPHETH.uniformDist k :=
  FiniteCoins.uniformDist_take k n h
end PPSLattice


end FILE_ReplayCodecLaws

section FILE_UniformSteps

namespace PPSLattice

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
theorem uniformDist_append (m n : ℕ) :
    (AvgPHETH.uniformDist m).bind (fun a => (AvgPHETH.uniformDist n).map (a ++ ·)) =
      AvgPHETH.uniformDist (m+n) :=
  FiniteCoins.uniformDist_bind_append m n


end PPSLattice

end FILE_UniformSteps

section FILE_EventPoint

namespace PPSLattice.EventApprox

theorem bind_point {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (test : α → PMF β) (b : β) :
    (p.bind test) b ≤ (q.bind test) b + ε := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using (h.bind_input test {b}).1

end PPSLattice.EventApprox

end FILE_EventPoint

section FILE_TuplePoly

namespace PPSLattice
theorem tupleBits_poly : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

theorem untupleBits_poly : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩


end PPSLattice

end FILE_TuplePoly

section FILE_BinaryPoly

namespace PPSLattice

theorem poly_binaryDigits : Poly (Nat.bits : ℕ → List Bool) :=
  ⟨PolyProgram.natAsList⟩

theorem poly_wordValue : Poly (Word.value : List Bool → ℕ) :=
  ⟨BooleanLists.valueProgram⟩

end PPSLattice

end FILE_BinaryPoly

section FILE_Hybrid56ReplayRuntime
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal BigOperators
namespace BeyondDS

theorem tup_two_length (a b : Str) : (tup [a,b]).length = 2*a.length+2*b.length+4 := by
  simp [tup, selfDelim]
  omega
theorem tuple_leftInverse : Function.LeftInverse untup tup := untup_tup_checked

end BeyondDS
namespace PPSLattice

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


end PPSLattice
namespace PPSLattice.ReactiveTape

theorem step_poly (f : Step) (hf : Poly f) : Poly (step f) := by
  let request (p : State × Bool) := p.1
  have hTape : Poly (fun p : State × Bool => p.1.2.2) := by fun_prop
  have hSlots : Poly (fun p : State × Bool => p.1.1.2.2.length) := by fun_prop
  have hFrame : Poly (fun p : State × Bool => p.1.2.1) := by fun_prop
  let fromStep (p : State × Bool) :=
    f (p.1.1.1,p.1.2.1.2.2,p.1.2.2.take p.1.1.2.2.length)
  have hr : Poly fromStep := Poly.comp (f := f) hf
    (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (takeBits_poly hTape hSlots)))
  let out (p : State × Bool) := if p.1.2.1.1 then p.1.2.1 else fromStep p
  have hDone : Poly (fun p : State × Bool => decide (p.1.2.1.1 = true)) := by
    simpa using (show Poly (fun p : State × Bool => p.1.2.1.1) by fun_prop)
  have hOut : Poly out := Poly.ite_prop hDone hFrame hr
  have hFlag := Poly.comp Poly.fst hOut
  have hBit := Poly.comp (Poly.comp Poly.fst Poly.snd) hOut
  have hData := takeBits_poly (Poly.comp (Poly.comp Poly.snd Poly.snd) hOut)
    (show Poly (fun p : State × Bool => p.1.1.2.1.length) by fun_prop)
  exact Poly.pair (by fun_prop) (Poly.pair (Poly.pair hFlag (Poly.pair hBit hData)) (dropBits_poly hTape hSlots))

private theorem step_bounds (f : Step) (s : State) (u : Bool) :
    (step f (s,u)).1 = s.1 ∧
      (step f (s,u)).2.1.2.2.length ≤ s.1.2.1.length ∧
      (step f (s,u)).2.2.length ≤ s.2.2.length := by
  dsimp [step]
  exact ⟨rfl,List.length_take_le _ _,by simp⟩

private theorem fold_bounds (f : Step) (as : Str) (s : State) :
    let r := as.foldl (fun s b => step f (s,b)) s
    r.1 = s.1 ∧ r.2.1.2.2.length ≤ max s.2.1.2.2.length s.1.2.1.length ∧
      r.2.2.length ≤ s.2.2.length := by
  induction as generalizing s with
  | nil => exact ⟨rfl,le_max_left _ _,le_refl _⟩
  | cons b as ih =>
    obtain ⟨hr,hm,ht⟩ := ih (step f (s,b))
    obtain ⟨hc,hm',ht'⟩ := step_bounds f s b
    refine ⟨hr.trans hc,hm.trans ?_,ht.trans ht'⟩
    rw [hc,max_eq_right hm']
    exact le_max_right _ _

private theorem frame_enc_length (s : Frame) : (enc s).length = 3*s.2.2.length+6 := by
  change (encodePair encodeBool (encodePair encodeBool (encodeList encodeBool)) s).length = _
  simp [encodePair_length, encodeBool, BooleanLists.length]
  omega

private theorem fold_size_bound (f : Step) (as : Str) (s : State) (pre suf : Str)
    (_ : as = pre++suf) :
    (enc (pre.foldl (fun s b => step f (s,b)) s)).length ≤
      ((4 : Polynomial ℕ)*X+4).eval (enc (as,s)).length := by
  let r := pre.foldl (fun s b => step f (s,b)) s
  obtain ⟨hCfg,hFrame,hTape⟩ := fold_bounds f pre s
  have hGuard : s.1.2.1.length ≤ (enc s.1).length := by
    change s.1.2.1.length ≤ (encodePair (encodeList encodeBool)
      (encodePair (encodeList encodeBool) (encodeList encodeBool)) s.1).length
    simp only [encodePair_length, BooleanLists.length]
    omega
  change (enc r).length ≤ _
  have hSize (t : State) : (enc t).length = 2*(enc t.1).length+1+
      (2*(enc t.2.1).length+1+(enc t.2.2).length) := by
    have h₁ : (enc t).length = 2*(enc t.1).length+1+(enc t.2).length :=
      encodePair_length (α:=Config) (β:=Frame × Str) enc enc t
    have h₂ : (enc t.2).length = 2*(enc t.2.1).length+1+(enc t.2.2).length :=
      encodePair_length (α:=Frame) (β:=Str) enc enc t.2
    rw [h₁,h₂]
  have hA : (enc (as,s)).length = 2*(enc as).length+1+(enc s).length := encodePair_length _ _ _
  change r.1 = s.1 at hCfg
  change r.2.2.length ≤ s.2.2.length at hTape
  rw [hSize r,hA,hSize s,hCfg,frame_enc_length,frame_enc_length]
  change _ ≤ _
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  have ht : (enc r.2.2).length ≤ (enc s.2.2).length := by
    change (encodeList encodeBool r.2.2).length ≤ (encodeList encodeBool s.2.2).length
    simp only [BooleanLists.length]
    omega
  change r.2.1.2.2.length ≤ max _ _ at hFrame
  omega

theorem fold_poly (f : Step) (hf : Poly f) :
    Poly (fun p : Str × State => p.1.foldl (fun s b => step f (s,b)) p.2) :=
  ⟨(step_poly f hf).program.listFold false ((4 : Polynomial ℕ)*X+4) (fold_size_bound f)⟩

theorem run_poly (f : Step) (hf : Poly f) : Poly (run f) := by
  have hFold := fold_poly f hf
  have hEnd : Poly (fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) := by
    have hBit := Poly.list_head_comp false (show Poly (fun s : State => s.2.2) by fun_prop)
    rw [show (fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) =
      fun s => if s.2.1.1 = true then s.2.1.2.1 else s.2.2.head?.getD false by
        funext s; simp]
    have hDone : Poly (fun s : State => decide (s.2.1.1 = true)) := by
      simpa using (show Poly (fun s : State => s.2.1.1) by fun_prop)
    exact Poly.ite_prop hDone (by fun_prop) hBit
  exact Poly.comp (f := fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) hEnd hFold

private theorem fold_terminal (f : Step) (as : Str) (s : State)
    (h : s.2.1.1 = true) :
    (as.foldl (fun s b => step f (s,b)) s).2.1.1 = true ∧
    (as.foldl (fun s b => step f (s,b)) s).2.1.2.1 = s.2.1.2.1 := by
  induction as generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons b as ih =>
    have hs : (step f (s,b)).2.1.1 = true := by simp [step,h]
    have hb : (step f (s,b)).2.1.2.1 = s.2.1.2.1 := by simp [step,h]
    obtain ⟨h₁,h₂⟩ := ih (step f (s,b)) hs
    exact ⟨h₁,h₂.trans hb⟩

theorem run_terminal (f : Step) (as : Str) (s : State)
    (h : s.2.1.1 = true) : run f (as,s) = s.2.1.2.1 := by
  obtain ⟨h₁,h₂⟩ := fold_terminal f as s h
  unfold run
  dsimp only
  rw [if_pos h₁]
  exact h₂

private theorem bind_congr_fair_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h _ ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

/-- The compiled fold on a single fair tape has the exact recursive
independent-coin game law. The last fair bit implements fuel exhaustion. -/
theorem run_uniform (f : Step) (cfg : Config) (fuel frame : Str) (bit : Bool) :
    (AvgPHETH.uniformDist (fuel.length*cfg.2.2.length+1)).map
      (fun tape => run f (fuel,cfg,(false,bit,frame),tape)) =
      law f cfg fuel.length frame := by
  induction fuel generalizing frame bit with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add,law]
    change (AvgPHETH.uniformDist (0+1)).map (fun tape => tape.headD false) = PMF.uniformOfFintype Bool
    rw [uniformDist_succ,uniformDist_zero,PMF.map_bind]
    simp [PMF.pure_map]
  | cons head fuel ih =>
    let w := cfg.2.2.length
    let k := fuel.length*w+1
    have hl : (head :: fuel).length*w+1 = w+k := by
      simp [w,k,Nat.succ_mul]
      omega
    rw [hl, ← uniformDist_append, PMF.map_bind]
    change ((AvgPHETH.uniformDist w).bind (fun pref => _)) = _
    rw [show (head :: fuel).length = fuel.length+1 from rfl, law]
    apply bind_congr_fair_support
    intro pref hp
    have hlen := uniformDist_support_length w hp
    let next := f (cfg.1,frame,pref)
    have hstep (suff : Str) :
        step f ((cfg,(false,bit,frame),pref++suff),head) =
          (cfg,(next.1,next.2.1,next.2.2.take cfg.2.1.length),suff) := by
      unfold step
      dsimp only [Prod.fst,Prod.snd]
      simp only [Bool.false_eq_true, if_false]
      rw [List.take_left' hlen,List.drop_left' hlen]
    rw [PMF.map_comp]
    have hfunc : ((fun tape => run f (head :: fuel,cfg,(false,bit,frame),tape)) ∘ (pref ++ ·)) =
        fun suff => run f (fuel,cfg,(next.1,next.2.1,next.2.2.take cfg.2.1.length),suff) := by
      funext suff
      unfold Function.comp run
      dsimp only [Prod.fst,Prod.snd,List.foldl_cons]
      rw [hstep]
    rw [hfunc]
    change _ = (if next.1 then PMF.pure next.2.1 else law f cfg fuel.length (next.2.2.take cfg.2.1.length))
    cases h : next.1 with
    | true =>
      simp only [if_true]
      have he : (fun suff => run f (fuel,cfg,(true,next.2.1,next.2.2.take cfg.2.1.length),suff)) =
          Function.const Str next.2.1 :=
        funext (fun suff => run_terminal f fuel (cfg,(true,next.2.1,next.2.2.take cfg.2.1.length),suff) rfl)
      rw [he,PMF.map_const]
    | false =>
      exact ih (next.2.2.take cfg.2.1.length) next.2.1
theorem law_succ_eq (f : Step) (cfg : Config) (n : ℕ) (frame : Str) :
    law f cfg (n+1) frame = (compiledStepLaw f cfg frame).bind (resume (law f cfg n)) := by
  unfold law compiledStepLaw
  rw [PMF.bind_map]
  congr 1
  funext c
  unfold observe Function.comp
  dsimp only
  by_cases h : (f (cfg.1,frame,c)).1 = true <;> simp [resume,h]

theorem ppsAbort_step_eq (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool)
    (remaining : ℕ) (state input : Str) :
    ppsRunAbortQuery E A lam N crs msk istar payload reject (remaining+1) state input =
      (abortStep E A lam N crs msk istar payload reject remaining state input).bind
        (resumePPS (ppsRunAbortQuery E A lam N crs msk istar payload reject remaining)) := by
  unfold abortStep
  rw [ppsRunAbortQuery,PMF.bind_bind]
  apply congrArg (PMF.bind (A.activate lam state input))
  funext r
  cases decPMove r.2 with
  | guess b =>
    simp [fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]
  | query i mu =>
    by_cases h : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
    · simp only [if_pos h,PMF.bind_bind]
      apply congrArg (PMF.bind (E.skEnc lam N crs msk i mu))
      funext ct
      split <;> simp [resumePPS]
    · simp only [if_neg h, PMF.pure_bind, resumePPS]
  | setS S =>
    by_cases h : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
    · simp only [if_pos h,PMF.bind_bind]
      apply congrArg (PMF.bind (E.kgen lam N crs msk S))
      funext sk
      cases remaining with
      | zero => simp [fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]
      | succ n =>
        rw [PMF.bind_bind]
        apply congrArg (PMF.bind (A.activate lam r.1 sk))
        funext r'
        cases decPMove r'.2 <;> simp [fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]
    · simp [h,fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]


end PPSLattice.ReactiveTape
namespace PPSLattice.ReactiveTape

@[local fun_prop] theorem nativeField_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

@[local fun_prop] theorem nativeBits_poly : Poly decBin :=
  ⟨poly_wordValue.program.congr _ (fun w => (decBin_eq_wordValue w).symm)⟩

@[local fun_prop] theorem nativeGetD_poly (i : ℕ) : Poly (fun w : Str => w.getD i false) :=
  Poly.list_getD_comp false Poly.identity (Automatic.Poly.const i)

@[local fun_prop] theorem nativeTag_poly (b : Bool) : Poly (nativeTag b) := by
  have h : Poly (fun w : Str => decide (w.getD 1 false = b)) := by
    cases b with
    | false =>
      refine ⟨(Poly.comp Poly.bool_not (nativeGetD_poly 1)).program.congr _ ?_⟩
      intro w
      cases w.getD 1 false <;> rfl
    | true =>
      refine ⟨(nativeGetD_poly 1).program.congr _ ?_⟩
      intro w
      cases w.getD 1 false <;> rfl
  unfold nativeTag
  fun_prop

theorem nativeTag_iff (b : Bool) (w : Str) : nativeTag b w = true ↔ w = [false,b] := by
  cases w with
  | nil => simp [nativeTag]
  | cons a w =>
    cases w with
    | nil => simp [nativeTag]
    | cons c tail =>
      cases a <;> cases c <;> cases b <;> cases tail <;> simp [nativeTag]

@[local fun_prop] theorem validNativeQuery_poly : Poly validNativeQuery := by
  have h : Poly (fun p : ℕ × ℕ × ℕ × Str × ℕ =>
      decide (1 ≤ p.2.2.1) && decide (p.2.2.1 ≤ p.1) &&
        !(decide (p.2.2.1 = p.2.1)) && decide (p.2.2.2.1.length = p.2.2.2.2)) := by
    fun_prop
  exact ⟨h.program.congr _ (fun p => by simp [validNativeQuery,Finset.mem_Icc,Bool.and_assoc])⟩

@[local fun_prop] theorem validNativeSet_poly : Poly validNativeSet := by
  have hS : Poly (fun p : NativeSetInput => BeyondDS.untup p.2.2.2) :=
    Poly.comp untupleBits_poly (by fun_prop)
  have hB : Poly (fun p : NativeSetInput × Str => nativeSetBad p.1.1 p.2) := by
    unfold nativeSetBad
    fun_prop
  have hM : Poly (fun p : NativeSetInput × Str => nativeSetMatches p.1.2.1 p.2) := by
    unfold nativeSetMatches
    fun_prop
  have hRange : Poly (fun p : NativeSetInput => ((BeyondDS.untup p.2.2.2).filter (nativeSetBad p.1)).isEmpty) :=
    Poly.comp Poly.list_empty (Poly.list_filter hB hS)
  have hChoose : Poly (fun p : NativeSetInput => !((BeyondDS.untup p.2.2.2).filter (nativeSetMatches p.2.1)).isEmpty) :=
    Poly.comp Poly.bool_not (Poly.comp Poly.list_empty (Poly.list_filter hM hS))
  have hIf : Poly (fun p : NativeSetInput => if p.2.2.1 then
      !(!((BeyondDS.untup p.2.2.2).filter (nativeSetMatches p.2.1)).isEmpty)
    else !((BeyondDS.untup p.2.2.2).filter (nativeSetMatches p.2.1)).isEmpty) :=
    Poly.ite_prop (by simpa using (show Poly (fun p : NativeSetInput => p.2.2.1) by fun_prop))
      (Poly.comp Poly.bool_not hChoose) hChoose
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and (Poly.pair hRange hIf)

private theorem filter_empty_iff {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).isEmpty = true ↔ ∀ x ∈ L, p x = false := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : p a <;> simp [h,ih]

private theorem filter_nonempty_iff {α : Type} (p : α → Bool) (L : List α) :
    (!(L.filter p).isEmpty) = true ↔ ∃ x ∈ L, p x = true := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : p a <;> simp [h,ih]

theorem validNativeSet_iff (N istar : ℕ) (payload : Bool) (w : Str) :
    validNativeSet (N,istar,payload,w) = true ↔
      decSet w ⊆ Finset.Icc 1 N ∧
        ((payload = true ∧ istar ∉ decSet w) ∨ (payload = false ∧ istar ∈ decSet w)) := by
  have hRange : ((BeyondDS.untup w).filter (nativeSetBad N)).isEmpty = true ↔
      decSet w ⊆ Finset.Icc 1 N := by
    rw [filter_empty_iff]
    simp [nativeSetBad,decSet,Finset.subset_iff,Finset.mem_Icc,List.mem_map]
  have hChoose : (!((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty) = true ↔
      istar ∈ decSet w := by
    rw [filter_nonempty_iff]
    simp [nativeSetMatches,decSet,List.mem_map]
  change (((BeyondDS.untup w).filter (nativeSetBad N)).isEmpty &&
    (if payload then !(!((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty)
     else !((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty)) = true ↔ _
  rw [Bool.and_eq_true,hRange]
  cases payload
  · simpa only [Bool.false_eq_true,if_false,false_and,true_and,false_or] using
      (and_congr_right (fun _ => hChoose) :
        (_ ∧ (!((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty) = true) ↔
          (_ ∧ istar ∈ decSet w))
  · simp only [if_true,Bool.true_eq,Bool.false_eq_true,true_and]
    rw [← hChoose]
    cases ((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty <;> simp

private theorem nativeBoolIte {α β : Type} [Coding α] [Coding β]
    {test : α → Bool} {f g : α → β} (ht : Poly test) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => if test x then f x else g x) :=
  Poly.ite_prop (show Poly (fun x => decide (test x = true)) by simpa using ht) hf hg

theorem nativeAfter_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (sampleEnc : NativeEnc) (hEnc : Poly sampleEnc) (sampleKey : NativeKey) (hKey : Poly sampleKey)
    (reject : NativeReject) (hReject : Poly reject) :
    Poly (nativeAfter A sampleEnc sampleKey reject) := by
  have hFrame : Poly (fun p : ℕ × Str × Str => ppsFrame p.1 p.2.1 p.2.2) := by
    exact Poly.comp tupleBits_poly
      (Poly.comp (f := fun p : Str × Str × Str => [p.1,p.2.1,p.2.2]) (by fun_prop)
        (Poly.pair (Poly.comp poly_binaryDigits Poly.fst) Poly.snd))
  let clock (p : NativeAfterInput) := p.1
  let N (p : NativeAfterInput) := p.2.1
  let istar (p : NativeAfterInput) := p.2.2.1
  let payload (p : NativeAfterInput) := p.2.2.2.1
  let ctx (p : NativeAfterInput) := p.2.2.2.2.1
  let remaining (p : NativeAfterInput) := p.2.2.2.2.2.1
  let r (p : NativeAfterInput) := p.2.2.2.2.2.2.1
  let aux (p : NativeAfterInput) := p.2.2.2.2.2.2.2.1
  let last (p : NativeAfterInput) := p.2.2.2.2.2.2.2.2.1
  let fair (p : NativeAfterInput) := p.2.2.2.2.2.2.2.2.2
  let tag (p : NativeAfterInput) := nativeField 0 (r p).2
  let arg (p : NativeAfterInput) := nativeField 1 (r p).2
  let mu (p : NativeAfterInput) := nativeField 2 (r p).2
  let ct (p : NativeAfterInput) := sampleEnc (ctx p,decBin (arg p),mu p,aux p)
  let sk (p : NativeAfterInput) := sampleKey (ctx p,arg p,aux p)
  have hTag (b : Bool) : Poly (fun p : NativeAfterInput => nativeTag b (tag p)) := by
    dsimp [tag,r]
    fun_prop
  have hQuery : Poly (fun p : NativeAfterInput =>
      validNativeQuery (N p,istar p,decBin (arg p),mu p,(clock p).length)) := by
    dsimp [N,istar,arg,r,mu,clock]
    fun_prop
  have hSet : Poly (fun p : NativeAfterInput =>
      nativeTag true (tag p) && validNativeSet (N p,istar p,payload p,arg p) && decide (0 < remaining p)) := by
    dsimp [tag,N,istar,payload,arg,r,remaining]
    fun_prop
  have hCt : Poly ct := Poly.comp (f:=sampleEnc) hEnc (by dsimp [ctx,arg,mu,aux,r]; fun_prop)
  have hSk : Poly sk := Poly.comp (f:=sampleKey) hKey (by dsimp [ctx,arg,aux,r]; fun_prop)
  have hStop : Poly (fun p : NativeAfterInput => reject (ctx p,ct p)) :=
    Poly.comp (f:=reject) hReject (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.1); fun_prop) hCt)
  have hCont {input : NativeAfterInput → Str} (hInput : Poly input) :
      Poly (fun p : NativeAfterInput => (false,false,ppsFrame (remaining p) (r p).1 (input p))) :=
    Poly.pair (Automatic.Poly.const false) (Poly.pair (Automatic.Poly.const false)
      (Poly.comp (f:=fun p : ℕ × Str × Str => ppsFrame p.1 p.2.1 p.2.2) hFrame
        (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.1); fun_prop) (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.2.1.1); fun_prop) hInput))))
  have hFail : Poly (fun p : NativeAfterInput => ((true,fair p,[]) : Frame)) := by
    dsimp [fair]
    fun_prop
  have hDone := Automatic.Poly.const (α:=NativeAfterInput) ((true,false,[]) : Frame)
  have hEncBranch : Poly (fun p : NativeAfterInput =>
      if reject (ctx p,ct p) then (true,false,[]) else (false,false,ppsFrame (remaining p) (r p).1 (ct p))) :=
    nativeBoolIte hStop hDone (hCont hCt)
  have hQueryBranch := nativeBoolIte hQuery hEncBranch (hCont (Automatic.Poly.const ([] : Str)))
  let terminal (p : NativeAfterInput) := reactiveStep A (clock p).length (r p).1 (sk p) (last p)
  have hTerminal : Poly terminal := Poly.comp (reactiveStep_poly A hA)
    (Poly.pair (by exact Poly.fst) (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.2.1.1); fun_prop)
      (Poly.pair hSk (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.2.2.2.1); fun_prop))))
  have hFinal (i : ℕ) : Poly (fun p : NativeAfterInput => nativeField i (terminal p).2) :=
    Poly.comp (nativeField_poly i) (Poly.comp Poly.snd hTerminal)
  have hFinalTag (b : Bool) := Poly.comp (nativeTag_poly b) (hFinal 0)
  have hIsMove := Poly.comp Poly.bool_or (Poly.pair (hFinalTag false) (hFinalTag true))
  have hFinalBit := Poly.comp (nativeGetD_poly 0) (hFinal 1)
  have hGuess : Poly (fun p : NativeAfterInput => ((true,(nativeField 1 (terminal p).2).getD 0 false,[]) : Frame)) :=
    Poly.pair (Automatic.Poly.const true) (Poly.pair hFinalBit (Automatic.Poly.const ([] : Str)))
  have hTerminalBranch := nativeBoolIte hIsMove hFail hGuess
  exact nativeBoolIte (hTag false) hQueryBranch
    (nativeBoolIte hSet hTerminalBranch hFail)

theorem nativeStep_poly (A : RestrictedDec.Adversary) (hA : Poly A.f) (sampleEnc : NativeEnc)
    (hEnc : Poly sampleEnc) (sampleKey : NativeKey) (hKey : Poly sampleKey) (reject : NativeReject)
    (hReject : Poly reject) : Poly (nativeStep A sampleEnc sampleKey reject) := by
  apply Poly.comp (f := nativeAfter A sampleEnc sampleKey reject)
    (nativeAfter_poly A hA sampleEnc hEnc sampleKey hKey reject hReject)
  let field (i : ℕ) (p : Str × Str × Str) := nativeField i p.1
  let ff (i : ℕ) (p : Str × Str × Str) := nativeField i p.2.1
  let clock (p : Str × Str × Str) := field 0 p
  let n (p : Str × Str × Str) := A.p.eval (clock p).length
  let a (p : Str × Str × Str) := (field 4 p).length
  have hField (i : ℕ) : Poly (field i) := Poly.comp (nativeField_poly i) Poly.fst
  have hFrameField (i : ℕ) : Poly (ff i) := Poly.comp (nativeField_poly i) (by fun_prop)
  have hCount : Poly (fun p : Str × Str × Str => decBin (ff 0 p)-1) :=
    Poly.comp (f := fun v : ℕ => v-1) (by fun_prop) (Poly.comp nativeBits_poly (hFrameField 0))
  have hn : Poly n := Poly.comp (poly_eval_polynomial A.p) (Poly.comp Poly.list_length (hField 0))
  have ha : Poly a := Poly.comp Poly.list_length (hField 4)
  have hnA : Poly (fun p : Str × Str × Str => n p + a p) := Poly.comp Poly.nat_add (Poly.pair hn ha)
  have hT : Poly (fun p : Str × Str × Str => p.2.2) := by fun_prop
  have hFirst := Poly.comp (reactiveStep_poly A hA)
    (Poly.pair (hField 0) (Poly.pair (hFrameField 1) (Poly.pair (hFrameField 2) hT)))
  have hAux := takeBits_poly (dropBits_poly hT hn) ha
  have hLast := dropBits_poly hT hnA
  have hFair := Poly.list_getD_comp false hT (Poly.comp Poly.nat_add (Poly.pair hnA hn))
  have hCoins := Poly.pair hAux (Poly.pair hLast hFair)
  have hConv := Poly.pair (hField 5) (Poly.pair hCount (Poly.pair hFirst hCoins))
  have hBounds := Poly.pair (Poly.comp nativeBits_poly (hField 1))
    (Poly.pair (Poly.comp nativeBits_poly (hField 2))
      (Poly.pair (Poly.comp (nativeGetD_poly 0) (hField 3)) hConv))
  exact Poly.pair (hField 0) hBounds

end PPSLattice.ReactiveTape

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace PPSLattice.ReactiveTape

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary

private theorem bind_congr_support' {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h _ ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

private theorem uniformDist_one_eq :
    AvgPHETH.uniformDist 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
  rw [show (1 : ℕ) = 0+1 by decide,uniformDist_succ,uniformDist_zero]
  simp only [PMF.pure_map]
  rfl

private theorem map_tape_four {α : Type} (f : Str → α) (n a : ℕ) :
    (AvgPHETH.uniformDist (n+a+n+1)).map f =
      (AvgPHETH.uniformDist n).bind fun u =>
        (AvgPHETH.uniformDist a).bind fun v =>
          (AvgPHETH.uniformDist n).bind fun w =>
            (PMF.uniformOfFintype Bool).map (fun b => f (u++v++w++[b])) := by
  rw [show n+a+n+1 = n+(a+(n+1)) by omega]
  symm
  simp_rw [List.append_assoc]
  rw [← uniformDist_append,PMF.map_bind]
  congr 1
  funext u
  rw [PMF.map_comp, ← uniformDist_append, PMF.map_bind]
  congr 1
  funext v
  rw [PMF.map_comp, ← uniformDist_append, PMF.map_bind]
  congr 1
  funext w
  rw [PMF.map_comp,uniformDist_one_eq,PMF.map_comp]
  rfl

private theorem decBin_encBin (n : ℕ) : decBin (encBin n) = n := by
  simp [decBin_eq_wordValue,encBin,Word.value_bits]

/-- The finite machine uses the original first activation and independent fresh
coins for the selected oracle response, last activation, and fair fallback. -/
theorem nativeStep_joint (A : RestrictedDec.Adversary) (sampleEnc : NativeEnc)
    (sampleKey : NativeKey) (reject : NativeReject)
    (clock : Str) (N istar : ℕ) (payload : Bool) (aux cap ctx : Str)
    (remaining : ℕ) (state input : Str) :
    let n := A.p.eval clock.length
    let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    compiledStepLaw (nativeStep A sampleEnc sampleKey reject) cfg (ppsFrame (remaining+1) state input) =
      (A.activate clock.length state input).bind fun r =>
        (AvgPHETH.uniformDist aux.length).bind fun v =>
          (AvgPHETH.uniformDist n).bind fun w =>
            (PMF.uniformOfFintype Bool).map (fun b =>
              observe cfg (nativeAfter A sampleEnc sampleKey reject
                (clock,N,istar,payload,ctx,remaining,r,v,w,b))) := by
  dsimp only
  unfold compiledStepLaw
  simp only [List.length_replicate]
  rw [map_tape_four, ← reactiveStep_uniform A clock.length (A.p.eval clock.length) state input le_rfl,
    PMF.bind_map]
  apply bind_congr_support'
  intro u hu
  have hU := PPSLattice.uniformDist_support_length _ hu
  apply bind_congr_support'
  intro v hv
  have hV := PPSLattice.uniformDist_support_length _ hv
  apply bind_congr_support'
  intro w hw
  have hW := PPSLattice.uniformDist_support_length _ hw
  congr 1
  funext b
  unfold nativeStep
  dsimp only
  have hCtx := BeyondDS.tuple_leftInverse [clock,encBin N,encBin istar,[payload],aux,ctx]
  have hFrame := BeyondDS.tuple_leftInverse [encBin (remaining+1),state,input]
  simp only [nativeField,nativeContext,ppsFrame,hCtx,hFrame,List.getD_cons_zero,List.getD_cons_succ,
    decBin_encBin, Nat.add_sub_cancel]
  have hUV : (u++v).length = A.p.eval clock.length+aux.length := by simp [hU,hV]
  have hUVW : (u++v++w).length = A.p.eval clock.length+aux.length+A.p.eval clock.length := by simp only [List.length_append,hU,hV,hW]
  have ht : (u++v++w++[b]).take (A.p.eval clock.length) = u := by
    simp only [List.append_assoc]
    rw [List.take_left' hU]
  have hx : ((u++v++w++[b]).drop (A.p.eval clock.length)).take aux.length = v := by
    simp only [List.append_assoc]
    rw [List.drop_left' hU,List.take_left' hV]
  have hy : (u++v++w++[b]).drop (A.p.eval clock.length+aux.length) = w++[b] := by
    rw [List.append_assoc (u++v),List.drop_left' hUV]
  have hz : (u++v++w++[b]).getD (A.p.eval clock.length+aux.length+A.p.eval clock.length) false = b := by
    rw [← hUVW,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    simp
  have hr : reactiveStep A clock.length state input (u++v++w++[b]) =
      reactiveStep A clock.length state input u := by
    unfold reactiveStep
    dsimp only
    have hTake : u.take (A.p.eval clock.length) = u := List.take_of_length_le hU.le
    rw [ht,hTake]
  -- Taking the budget prefix discards the final fair fallback bit.
  have hl (w0 sk : Str) : reactiveStep A clock.length w0 sk (w++[b]) =
      reactiveStep A clock.length w0 sk w := by
    unfold reactiveStep
    dsimp only
    have hTake : w.take (A.p.eval clock.length) = w := List.take_of_length_le hW.le
    rw [List.take_left' hW,hTake]
  rw [hx,hy,hz,hr]
  unfold nativeAfter nativeField
  dsimp only
  rw [hl]

end PPSLattice.ReactiveTape


set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PPSLattice.ReactiveTape

open QAlgorithms.Complexity
open scoped ENNReal

private def unboundedObs (r : Frame) : Bool ⊕ Str :=
  if r.1 then .inl r.2.1 else .inr r.2.2

private theorem observe_eq_of_cap (cfg : Config) (r : Frame)
    (h : r.1 = false → r.2.2.length ≤ cfg.2.1.length) : observe cfg r = unboundedObs r := by
  unfold observe unboundedObs
  cases hb : r.1
  · simp [List.take_of_length_le (h hb)]
  · simp

private theorem bind_congr_on_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h _ ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

private theorem state_length_of_activate_support (A : RestrictedDec.Adversary) (lam : ℕ)
    (s i : Str) (r : Str × Str) (hr : r ∈ (A.activate lam s i).support) :
    r.1.length ≤ A.p.eval lam := by
  rw [← reactiveStep_uniform A lam (A.p.eval lam) s i le_rfl, PMF.mem_support_map_iff] at hr
  obtain ⟨d,_,rfl⟩ := hr
  exact List.length_take_le _ _

private theorem move_length_of_activate_support (A : RestrictedDec.Adversary) (lam : ℕ)
    (s i : Str) (r : Str × Str) (hr : r ∈ (A.activate lam s i).support) :
    r.2.length ≤ A.p.eval lam := by
  rw [← reactiveStep_uniform A lam (A.p.eval lam) s i le_rfl, PMF.mem_support_map_iff] at hr
  obtain ⟨d,_,rfl⟩ := hr
  exact List.length_take_le _ _

open BeyondDS in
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

theorem nativeField_length (i : ℕ) (w : Str) : (nativeField i w).length ≤ w.length := by
  unfold nativeField
  rw [List.getD_eq_getElem?_getD]
  cases h : (BeyondDS.untup w)[i]? with
  | none => simp
  | some s =>
    have hs : s ∈ BeyondDS.untupAux [] w := by
      change s ∈ BeyondDS.untup w
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
      rw [← he]
      exact List.getElem_mem _
    simpa only [Option.getD_some,List.length_nil,zero_add] using field_length_le_aux [] w s hs

private theorem eventApprox_bind_kernel_supported {α β : Type} (p : PMF α)
    {f g : α → PMF β} {ε : ℝ≥0∞} (h : ∀ x ∈ p.support, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε := by
  classical
  let g' (a : α) := if a ∈ p.support then g a else f a
  have h' : p.bind g' = p.bind g := by
    apply bind_congr_on_support
    intro a ha
    simp only [g',if_pos ha]
  rw [← h']
  apply EventApprox.bind_kernel
  intro a
  by_cases ha : a ∈ p.support
  · simpa only [g',if_pos ha] using h a ha
  · simp only [g',if_neg ha]
    exact EventApprox.refl _ _

private theorem nativeAfter_length_bound (A : RestrictedDec.Adversary) (e : NativeEnc)
    (k : NativeKey) (j : NativeReject)
    (clock ctx cap : Str) (N istar rem : ℕ) (payload : Bool) (r : Str × Str)
    (v w : Str) (b : Bool)
    (hEmpty : (ppsFrame rem r.1 []).length ≤ cap.length)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      (ppsFrame rem r.1 (e (ctx,i,mu,v))).length ≤ cap.length) :
    let out := nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)
    out.1 = false → out.2.2.length ≤ cap.length := by
  unfold nativeAfter
  dsimp only
  split
  · split
    · rename_i hV
      have hc : decBin (nativeField 1 r.2) ∈ Finset.Icc 1 N ∧ decBin (nativeField 1 r.2) ≠ istar ∧
        (nativeField 2 r.2).length = clock.length := by simpa [validNativeQuery] using hV
      split
      · simp
      · exact fun _ => hEnc _ _ hc.1 hc.2.1 hc.2.2
    · exact fun _ => hEmpty
  · split
    · split <;> simp
    · simp

private theorem decPMove_ifs (o : Str) :
    decPMove o =
      if nativeTag false (nativeField 0 o) then
        .query (decBin (nativeField 1 o)) (nativeField 2 o)
      else if nativeTag true (nativeField 0 o) then .setS (decSet (nativeField 1 o))
      else .guess ((nativeField 1 o).getD 0 false) := by
  unfold decPMove nativeField
  dsimp only
  rw [List.headD_eq_getD]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [h]; rfl
  · next hs ht =>
    have hs' : nativeTag false ((BeyondDS.untup o).getD 0 []) ≠ true := fun h =>
      hs ((nativeTag_iff false _).mp h)
    have ht' : nativeTag true ((BeyondDS.untup o).getD 0 []) ≠ true := fun h =>
      ht ((nativeTag_iff true _).mp h)
    rw [if_neg hs',if_neg ht']

private noncomputable def fairOutcome : PMF (Bool ⊕ Str) :=
  (PMF.uniformOfFintype Bool).map Sum.inl

private noncomputable def lastOutcome (w : Str) : PMF (Bool ⊕ Str) :=
  match decPMove w with
  | .guess b => PMF.pure (.inl b)
  | _ => fairOutcome

private theorem lastOutcome_explicit (w : Str) :
    lastOutcome w = (PMF.uniformOfFintype Bool).map (fun b =>
      if nativeTag false (nativeField 0 w) || nativeTag true (nativeField 0 w) then .inl b
      else .inl ((nativeField 1 w).getD 0 false)) := by
  unfold lastOutcome
  rw [decPMove_ifs]
  by_cases hQ : nativeTag false (nativeField 0 w) = true
  · simp [hQ,fairOutcome]
  by_cases hS : nativeTag true (nativeField 0 w) = true
  · simp [hQ,hS,fairOutcome]
  · have hQ' : nativeTag false (nativeField 0 w) = false := Bool.eq_false_of_not_eq_true hQ
    have hS' : nativeTag true (nativeField 0 w) = false := Bool.eq_false_of_not_eq_true hS
    simp only [hQ',hS',Bool.false_eq_true,if_false,Bool.false_or,PMF.map,Function.comp_def,PMF.bind_const]

private noncomputable def encOutcome (reject : Str → Bool) (rem : ℕ) (s : Str) (ct : Str) :
    Bool ⊕ Str := if reject ct then .inl false else .inr (ppsFrame rem s ct)

private noncomputable def conditionalOutcome (A : RestrictedDec.Adversary)
    (lam N istar rem : ℕ) (payload : Bool) (r : Str × Str)
    (encSource : ℕ → Str → PMF Str) (keySource : Str → PMF Str) (reject : Str → Bool) :
    PMF (Bool ⊕ Str) :=
  match decPMove r.2 with
  | .query i mu =>
    if i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam then
      (encSource i mu).map (encOutcome reject rem r.1)
    else PMF.pure (.inr (ppsFrame rem r.1 []))
  | .setS S =>
    if S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) then
      if rem = 0 then fairOutcome else
        (keySource (nativeField 1 r.2)).bind fun sk => (A.activate lam r.1 sk).bind (lastOutcome ∘ Prod.snd)
    else fairOutcome
  | .guess _ => fairOutcome

private theorem compiledConditional_eq (A : RestrictedDec.Adversary) (e : NativeEnc)
    (k : NativeKey) (j : NativeReject) (clock aux ctx : Str)
    (N istar rem : ℕ) (payload : Bool) (r : Str × Str) :
    ( (AvgPHETH.uniformDist aux.length).bind fun v =>
        (AvgPHETH.uniformDist (A.p.eval clock.length)).bind fun w =>
          (PMF.uniformOfFintype Bool).map (fun b =>
            unboundedObs (nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)))) =
      conditionalOutcome A clock.length N istar rem payload r
        (fun i mu => (AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v)))
        (fun raw => (AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v)))
        (fun ct => j (ctx,ct)) := by
  unfold conditionalOutcome
  rw [decPMove_ifs]
  let tag := nativeField 0 r.2
  let arg := nativeField 1 r.2
  let i := decBin arg
  let mu := nativeField 2 r.2
  by_cases hQ : nativeTag false tag = true
  · have hQ' : nativeTag false (nativeField 0 r.2) = true := hQ
    simp only [hQ',if_true]
    by_cases hv : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = clock.length
    · have hv' : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = clock.length := hv
      have hV : validNativeQuery (N,istar,i,mu,clock.length) = true := by
        simpa [validNativeQuery] using hv'
      rw [if_pos hv']
      unfold nativeAfter
      dsimp only
      simp only [show nativeTag false (nativeField 0 r.2) = true from hQ,
        show validNativeQuery (N,istar,decBin (nativeField 1 r.2),nativeField 2 r.2,clock.length) = true from hV,if_true]
      rw [PMF.map_comp]
      change _ = (AvgPHETH.uniformDist aux.length).bind (fun v => PMF.pure
        (encOutcome (fun ct => j (ctx,ct)) rem r.1 (e (ctx,i,mu,v))))
      apply congrArg (PMF.bind (AvgPHETH.uniformDist aux.length))
      funext v
      rw [PMF.bind_const]
      change (PMF.uniformOfFintype Bool).map (fun _ =>
        unboundedObs (if j (ctx,e (ctx,i,mu,v)) then (true,false,[])
          else (false,false,ppsFrame rem r.1 (e (ctx,i,mu,v))))) = _
      cases hJ : j (ctx,e (ctx,i,mu,v)) <;>
        simp only [hJ,unboundedObs,encOutcome,Bool.false_eq_true,if_false,if_true,PMF.map,Function.comp_def,PMF.bind_const]
    · have hV : validNativeQuery (N,istar,i,mu,clock.length) = false := by simpa [validNativeQuery] using hv
      rw [if_neg hv]
      unfold nativeAfter
      dsimp only
      simp [hQ',show validNativeQuery (N,istar,decBin (nativeField 1 r.2),nativeField 2 r.2,clock.length) = false from hV,
        PMF.map,Function.comp_def,PMF.bind_const,unboundedObs]
  · have hQ' : nativeTag false (nativeField 0 r.2) = false := Bool.eq_false_of_not_eq_true hQ
    by_cases hS : nativeTag true tag = true
    · have hS' : nativeTag true (nativeField 0 r.2) = true := hS
      simp only [hQ',Bool.false_eq_true,if_false,hS',if_true]
      let S := decSet arg
      by_cases hv : S ⊆ Finset.Icc 1 N ∧
          ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · have hV : validNativeSet (N,istar,payload,arg) = true := (validNativeSet_iff _ _ _ _).2 hv
        rw [if_pos hv]
        by_cases h0 : rem = 0
        · rw [if_pos h0]
          unfold nativeAfter
          dsimp only
          simp [hQ',h0,unboundedObs,fairOutcome,PMF.bind_const]
        · rw [if_neg h0]
          have hPos : 0 < rem := Nat.pos_of_ne_zero h0
          unfold nativeAfter
          dsimp only
          simp only [hQ',Bool.false_eq_true,if_false,hS',show validNativeSet (N,istar,payload,nativeField 1 r.2) = true from hV,
            hPos,decide_true,Bool.true_and,if_true,PMF.bind_map,Function.comp_def]
          apply congrArg (PMF.bind (AvgPHETH.uniformDist aux.length))
          funext v
          rw [← reactiveStep_uniform _ _ (A.p.eval clock.length) r.1 (k (ctx,nativeField 1 r.2,v)) le_rfl,PMF.bind_map]
          apply congrArg (PMF.bind (AvgPHETH.uniformDist (A.p.eval clock.length)))
          funext w
          dsimp only [Function.comp_def]
          rw [lastOutcome_explicit]
          congr 1
          funext b
          split <;> rfl
      · have hV : validNativeSet (N,istar,payload,arg) = false :=
          Bool.eq_false_of_not_eq_true ((validNativeSet_iff _ _ _ _).not.mpr hv)
        rw [if_neg hv]
        unfold nativeAfter
        dsimp only
        simp [hQ',show validNativeSet (N,istar,payload,nativeField 1 r.2) = false from hV,
          unboundedObs,fairOutcome,PMF.bind_const]
    · have hS' : nativeTag true (nativeField 0 r.2) = false := Bool.eq_false_of_not_eq_true hS
      unfold nativeAfter
      dsimp only
      simp [hQ',hS',unboundedObs,fairOutcome,PMF.bind_const]

end PPSLattice.ReactiveTape

namespace PPSLattice.ReactiveTape

open QAlgorithms.Complexity
open scoped ENNReal

private theorem decPMove_setS_raw (w : Str) (S : Finset ℕ) (h : decPMove w = .setS S) :
    S = decSet (nativeField 1 w) := by
  rw [decPMove_ifs] at h
  split at h
  · contradiction
  · split at h
    · exact (PMove.setS.inj h).symm
    · contradiction

private theorem idealConditional_eq (E : PPS) (A : RestrictedDec.Adversary)
    (lam N istar rem : ℕ) (crs msk : Str) (payload : Bool)
    (reject : Str → Bool) (state input : Str) :
    (abortStep E A lam N crs msk istar payload reject rem state input).map (encodeOutcome rem) =
      (A.activate lam state input).bind fun r =>
        conditionalOutcome A lam N istar rem payload r (E.skEnc lam N crs msk)
          (fun raw => E.kgen lam N crs msk (decSet raw)) reject := by
  unfold abortStep
  rw [PMF.map_bind]
  apply congrArg (PMF.bind (A.activate lam state input))
  funext r
  unfold conditionalOutcome
  have hFair (count : ℕ) :
      ((PMF.uniformOfFintype Bool).map (Sum.inl : Bool → PPSOutcome)).map (encodeOutcome count) =
        fairOutcome := by
    rw [PMF.map_comp]
    rfl
  cases h : decPMove r.2 with
  | guess b => exact hFair rem
  | query i mu =>
    dsimp only
    by_cases hV : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
    · simp only [if_pos hV,PMF.map_bind]
      change (E.skEnc lam N crs msk i mu).bind _ =
        (E.skEnc lam N crs msk i mu).bind (PMF.pure ∘ encOutcome reject rem r.1)
      apply congrArg (PMF.bind (E.skEnc lam N crs msk i mu))
      funext ct
      unfold encOutcome
      cases hJ : reject ct <;> simp [hJ,PMF.pure_map,encodeOutcome]
    · simp only [if_neg hV]
      exact PMF.pure_map _ _
  | setS S =>
    dsimp only
    rw [← decPMove_setS_raw r.2 S h]
    by_cases hV : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
    · simp only [if_pos hV,PMF.map_bind]
      cases rem with
      | zero =>
        dsimp only
        rw [if_pos rfl,PMF.bind_const]
        exact hFair 0
      | succ n =>
        simp only [Nat.succ_ne_zero,if_false]
        apply congrArg (PMF.bind (E.kgen lam N crs msk S))
        funext sk
        rw [PMF.map_bind]
        apply congrArg (PMF.bind (A.activate lam r.1 sk))
        funext z
        unfold Function.comp lastOutcome
        cases decPMove z.2
        · exact hFair _
        · exact hFair _
        · exact PMF.pure_map _ _
    · simp only [if_neg hV]
      exact hFair rem

/-- The compiled PPS transition inherits the larger of any two primitive
sampler error bounds. The other branches and adversary actions are exact. -/
theorem nativeStep_approx_supported (A : RestrictedDec.Adversary) (E : PPS)
    (e : NativeEnc) (k : NativeKey) (j : NativeReject)
    (clock aux cap ctx crs msk : Str) (N istar rem : ℕ) (payload : Bool)
    (state input : Str) (ε : ℝ≥0∞)
    (hEmpty : ∀ t, t.length ≤ A.p.eval clock.length → (ppsFrame rem t []).length ≤ cap.length)
    (hCap : ∀ t i mu v, t.length ≤ A.p.eval clock.length →
      i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      (ppsFrame rem t (e (ctx,i,mu,v))).length ≤ cap.length)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v)))
        (E.skEnc clock.length N crs msk i mu) ε)
    (hKey : ∀ raw, raw.length ≤ A.p.eval clock.length → decSet raw ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ decSet raw) ∨ (payload = false ∧ istar ∈ decSet raw)) →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v)))
        (E.kgen clock.length N crs msk (decSet raw)) ε) :
    let n := A.p.eval clock.length
    let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    EventApprox (compiledStepLaw (nativeStep A e k j) cfg (ppsFrame (rem+1) state input))
      ((abortStep E A clock.length N crs msk istar payload (fun ct => j (ctx,ct)) rem state input).map
        (encodeOutcome rem)) ε := by
  dsimp only
  rw [nativeStep_joint,idealConditional_eq]
  let Source := A.activate clock.length state input
  let rej (ct : Str) := j (ctx,ct)
  let eP (i : ℕ) (mu : Str) := (AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v))
  let kP (raw : Str) := (AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v))
  let q (r : Str × Str) := conditionalOutcome A clock.length N istar rem payload r eP kP rej
  have hQ :
      (Source.bind fun r =>
          (AvgPHETH.uniformDist aux.length).bind fun v =>
            (AvgPHETH.uniformDist (A.p.eval clock.length)).bind fun w =>
              (PMF.uniformOfFintype Bool).map (fun b =>
                observe (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,cap,
                  List.replicate (A.p.eval clock.length + aux.length + A.p.eval clock.length + 1) false)
                  (nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)))) =
        Source.bind q := by
    apply bind_congr_on_support
    intro r hr
    have hLength := state_length_of_activate_support _ _ _ _ _ hr
    calc
      _ = (AvgPHETH.uniformDist aux.length).bind (fun v =>
          (AvgPHETH.uniformDist (A.p.eval clock.length)).bind fun w =>
            (PMF.uniformOfFintype Bool).map (fun b =>
              unboundedObs (nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)))) := by
        apply congrArg (PMF.bind (AvgPHETH.uniformDist aux.length))
        funext v
        apply congrArg (PMF.bind (AvgPHETH.uniformDist (A.p.eval clock.length)))
        funext w
        congr 1
        funext b
        exact observe_eq_of_cap _ _ (nativeAfter_length_bound A e k j clock ctx cap N istar rem payload
          r v w b (hEmpty _ hLength) (fun i mu => hCap _ i mu v hLength))
      _ = q r := compiledConditional_eq A e k j clock aux ctx N istar rem payload r
  rw [hQ]
  apply eventApprox_bind_kernel_supported
  intro r hr
  have hRawLen : (nativeField 1 r.2).length ≤ A.p.eval clock.length :=
    (nativeField_length 1 r.2).trans (move_length_of_activate_support A clock.length state input r hr)
  unfold q conditionalOutcome
  cases h : decPMove r.2 with
  | guess b => exact EventApprox.refl _ _
  | query i mu =>
    by_cases hv : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = clock.length
    · simp only [if_pos hv]
      exact (hEnc i mu hv.1 hv.2.1 hv.2.2).map _
    · simp only [if_neg hv]
      exact EventApprox.refl _ _
  | setS S =>
    have hRaw := decPMove_setS_raw r.2 S h
    by_cases hv : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
    · simp only [if_pos hv]
      split
      · exact EventApprox.refl _ _
      · rw [hRaw] at hv
        exact (hKey _ hRawLen hv.1 hv.2).bind_input _
    · simp only [if_neg hv]
      exact EventApprox.refl _ _

end PPSLattice.ReactiveTape


set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.ReactiveTape

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal

private theorem bool_mass (p : PMF Bool) : p true+p false = 1 := by
  simpa only [tsum_fintype,Fintype.sum_bool,add_comm] using p.tsum_coe

private theorem eventApprox_of_true {p q : PMF Bool} {ε : ℝ≥0∞}
    (h1 : p true ≤ q true+ε) (h2 : q true ≤ p true+ε) : EventApprox p q ε := by
  have hF1 : p false ≤ q false+ε := by
    apply (ENNReal.add_le_add_iff_left (PMF.apply_ne_top p true)).mp
    calc
      p true+p false = q true+q false := (bool_mass p).trans (bool_mass q).symm
      _ ≤ (p true+ε)+q false := add_le_add h2 le_rfl
      _ = _ := by ac_rfl
  have hF2 : q false ≤ p false+ε := by
    apply (ENNReal.add_le_add_iff_left (PMF.apply_ne_top q true)).mp
    calc
      q true+q false = p true+p false := (bool_mass q).trans (bool_mass p).symm
      _ ≤ (q true+ε)+p false := add_le_add h1 le_rfl
      _ = _ := by ac_rfl
  intro S
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · have h : S = Set.univ := by ext b; cases b <;> simp [*]
    subst S
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _),
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)]
    exact ⟨le_self_add,le_self_add⟩
  · have h : S = {true} := by ext b; cases b <;> simp [*]
    subst S
    simpa only [PMF.toOuterMeasure_apply_singleton] using And.intro h1 h2
  · have h : S = {false} := by ext b; cases b <;> simp [*]
    subst S
    simpa only [PMF.toOuterMeasure_apply_singleton] using And.intro hF1 hF2
  · have h : S = ∅ := by ext b; cases b <;> simp [*]
    subst S
    simp

/-- Correctness of the shared folded machine reduces to the pointwise
accuracy of a compiled PPS step. This theorem propagates a symmetric
per-step error with the exact fuel factor. -/
private theorem ppsAbort_tape_gap_supported (f : Step) (cfg : Config)
    (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool) (ε : ℝ≥0∞)
    (fuel : ℕ)
    (hStep : ∀ remaining < fuel, ∀ state input,
      EventApprox (compiledStepLaw f cfg (ppsFrame (remaining+1) state input))
        ((abortStep E A lam N crs msk istar payload reject remaining state input).map (encodeOutcome remaining)) ε)
    (state input : Str) :
    (law f cfg fuel (ppsFrame fuel state input)) true ≤
       (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel state input) true + (fuel : ℝ≥0∞)*ε ∧
    (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel state input) true ≤
       (law f cfg fuel (ppsFrame fuel state input)) true + (fuel : ℝ≥0∞)*ε := by
  induction fuel generalizing state input with
  | zero => simp [law,ppsRunAbortQuery]
  | succ fuel ih =>
    let actual := compiledStepLaw f cfg (ppsFrame (fuel+1) state input)
    let ideal := abortStep E A lam N crs msk istar payload reject fuel state input
    let actualTest := resume (law f cfg fuel)
    let idealTest := resumePPS (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel)
    let loss : ℝ≥0∞ := (fuel : ℝ≥0∞)*ε
    have hLocal (x : PPSOutcome) :
        (actualTest (encodeOutcome fuel x)) true ≤ (idealTest x) true+loss ∧
        (idealTest x) true ≤ (actualTest (encodeOutcome fuel x)) true+loss := by
      rcases x with b | ⟨s,w⟩
      · exact ⟨le_self_add,le_self_add⟩
      · exact ih (fun rem hRem => hStep rem (Nat.lt_succ_of_lt hRem)) s w
    have hUpper :
        ((ideal.map (encodeOutcome fuel)).bind actualTest) true ≤ (ideal.bind idealTest) true+loss := by
      rw [PMF.bind_map]
      exact bind_true_le_add_uniform _ _ _ _ (fun x => (hLocal x).1)
    have hLower :
        (ideal.bind idealTest) true ≤ ((ideal.map (encodeOutcome fuel)).bind actualTest) true+loss := by
      rw [PMF.bind_map]
      exact bind_true_le_add_uniform _ _ _ _ (fun x => (hLocal x).2)
    have h := hStep fuel (Nat.lt_succ_self _) state input
    have h₁ := h.bind_point actualTest true
    have h₂ := h.symm.bind_point actualTest true
    rw [law_succ_eq,ppsAbort_step_eq]
    change (actual.bind actualTest) true ≤ (ideal.bind idealTest) true+_ ∧
      (ideal.bind idealTest) true ≤ (actual.bind actualTest) true+_
    have hLoss : ((fuel+1 : ℕ) : ℝ≥0∞)*ε = loss+ε := by simp [loss,add_mul]
    constructor
    · calc
        _ ≤ ((ideal.map (encodeOutcome fuel)).bind actualTest) true+ε := h₁
        _ ≤ (ideal.bind idealTest) true+loss+ε := add_le_add hUpper le_rfl
        _ = _ := by rw [hLoss,add_assoc]
    · calc
        _ ≤ ((ideal.map (encodeOutcome fuel)).bind actualTest) true+loss := hLower
        _ ≤ (actual.bind actualTest) true+ε+loss := add_le_add h₂ le_rfl
        _ = _ := by rw [hLoss,add_assoc,add_comm ε loss]

/-- A native PPS replay on one fair tape is uniformly close in every Boolean
event, using the per-step error certificate for the actual finite kernels. -/
theorem nativeReplay_approx_supported (A : RestrictedDec.Adversary) (E : PPS)
    (e : NativeEnc) (k : NativeKey) (j : NativeReject)
    (clock aux cap ctx crs msk : Str) (N istar : ℕ) (payload : Bool)
    (fuel state input : Str) (ε : ℝ≥0∞)
    (hEmpty : ∀ rem < fuel.length, ∀ t, t.length ≤ A.p.eval clock.length → (ppsFrame rem t []).length ≤ cap.length)
    (hCap : ∀ rem < fuel.length, ∀ t i mu v, t.length ≤ A.p.eval clock.length →
      i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      (ppsFrame rem t (e (ctx,i,mu,v))).length ≤ cap.length)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v)))
        (E.skEnc clock.length N crs msk i mu) ε)
    (hKey : ∀ raw, raw.length ≤ A.p.eval clock.length → decSet raw ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ decSet raw) ∨ (payload = false ∧ istar ∈ decSet raw)) →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v)))
        (E.kgen clock.length N crs msk (decSet raw)) ε) :
    let n := A.p.eval clock.length
    let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    EventApprox
      ((AvgPHETH.uniformDist (fuel.length*cfg.2.2.length+1)).map fun coins =>
        run (nativeStep A e k j) (fuel,cfg,(false,false,ppsFrame fuel.length state input),coins))
      (ppsRunAbortQuery E A clock.length N crs msk istar payload (fun ct => j (ctx,ct)) fuel.length state input)
      ((fuel.length : ℝ≥0∞)*ε) := by
  dsimp only
  rw [run_uniform]
  let f := nativeStep A e k j
  let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
    cap,List.replicate (A.p.eval clock.length+aux.length+A.p.eval clock.length+1) false)
  have hStep (rem : ℕ) (hRem : rem < fuel.length) (s x : Str) :=
    nativeStep_approx_supported A E e k j clock aux cap ctx crs msk N istar rem payload s x ε
      (hEmpty rem hRem) (hCap rem hRem) hEnc hKey
  have h := ppsAbort_tape_gap_supported f cfg E A clock.length N crs msk istar payload
    (fun ct => j (ctx,ct)) ε fuel.length hStep state input
  exact eventApprox_of_true h.1 h.2

end PPSLattice.ReactiveTape


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

/-- Run a mission PPT sampler with the exact prefix of a shared finite tape. -/
def samplerFromTape (M : Str → Str) (p : ℕ[X]) (s : Str × Str) : Str :=
  M (BeyondDS.tup [s.1,s.2.take (p.eval s.1.length)])

theorem samplerFromTape_poly (M : Str → Str) (hM : Poly M) (p : ℕ[X]) :
    Poly (samplerFromTape M p) := by
  have hBudget : Poly (fun s : Str × Str => p.eval s.1.length) :=
    Poly.comp (f:=p.eval) (poly_eval_polynomial p) (by fun_prop)
  have hTake := takeBits_poly (Poly.snd (α:=Str) (β:=Str)) hBudget
  have hPair := Poly.pair Poly.fst hTake
  have hFields := Poly.comp (f:=fun s : Str × Str => [s.1,s.2]) (by fun_prop) hPair
  exact Poly.comp (f:=M) hM (Poly.comp (f:=BeyondDS.tup) tupleBits_poly hFields)

theorem samplerFromTape_law (M : Str → Str) (p : ℕ[X]) (x : Str) (n : ℕ)
    (hn : p.eval x.length ≤ n) :
    (AvgPHETH.uniformDist n).map (fun w => samplerFromTape M p (x,w)) =
      (AvgPHETH.uniformDist (p.eval x.length)).map (fun w => M (BeyondDS.tup [x,w])) := by
  change (AvgPHETH.uniformDist n).map ((fun w => M (BeyondDS.tup [x,w])) ∘ List.take (p.eval x.length)) = _
  rw [← PMF.map_comp,uniformDist_take _ _ hn]

/-- Any exact finite PPT law has a reusable tape consumer with a polynomial
coin budget and output length bound depending only on the coded input. -/
theorem pptSampler_fixedTape (hConvert : ∀ {f : Str → Str}, PolyTimeComputable f → Poly f)
    {ι : Type} (code : ι → Str) (law : ι → PMF Str) (h : PPTSampler code law) :
    ∃ (run : Str × Str → Str) (coins bound : ℕ[X]), Poly run ∧
      (∀ a n, coins.eval (code a).length ≤ n →
        (AvgPHETH.uniformDist n).map (fun w => run (code a,w)) = law a) ∧
      (∀ x w, (run (x,w)).length ≤ bound.eval x.length) := by
  obtain ⟨M,p,hM,hLaw⟩ := h
  have hMachine := hConvert hM
  let MM := (BooleanLists.packProgram.comp hMachine.program).comp BooleanLists.unpackProgram
  let bound := MM.sizeBound.comp (2*X+2*p+4)
  refine ⟨samplerFromTape M p,p,bound,samplerFromTape_poly M hMachine p,?_,?_⟩
  · intro a n hn
    rw [samplerFromTape_law M p _ n hn,hLaw a]
    unfold AvgPHETH.uniformDist
    rw [PMF.map_comp]
    rfl
  · intro x w
    let input := BeyondDS.tup [x,w.take (p.eval x.length)]
    have hInput : input.length ≤ (2*X+2*p+4 : ℕ[X]).eval x.length := by
      unfold input
      rw [BeyondDS.tup_two_length]
      have ht := List.length_take_le (p.eval x.length) w
      simp only [eval_add,eval_mul,eval_X,eval_ofNat]
      omega
    calc
      (samplerFromTape M p (x,w)).length ≤ MM.sizeBound.eval input.length := MM.length_bound input
      _ ≤ bound.eval x.length := by
        unfold bound
        rw [eval_comp]
        exact polynomial_eval_mono MM.sizeBound hInput

end PPSLattice


open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace PPSLattice

private def insertCanonical (l : List ℕ) (a : ℕ) : List ℕ :=
  l.filter (fun b => b < a) ++ a :: l.filter (fun b => a < b)

private theorem insertCanonical_pairwise (l : List ℕ) (a : ℕ)
    (h : l.Pairwise (· < ·)) : (insertCanonical l a).Pairwise (· < ·) := by
  unfold insertCanonical
  rw [List.pairwise_append,List.pairwise_cons]
  refine ⟨h.filter _,⟨?_,h.filter _⟩,?_⟩
  · intro b hb
    simpa only [List.mem_filter,decide_eq_true_eq] using (List.mem_filter.mp hb).2
  · intro b hb c hc
    have hb' : b < a := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hb).2
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hb'
    · have hc'' : a < c := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hc').2
      exact hb'.trans hc''

private theorem insertCanonical_finset (l : List ℕ) (a : ℕ) :
    (insertCanonical l a).toFinset = insert a l.toFinset := by
  ext b
  simp only [insertCanonical,List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_cons,
    decide_eq_true_eq,Finset.mem_insert]
  constructor
  · rintro (⟨hb,_⟩ | he | ⟨hb,_⟩)
    · exact Or.inr hb
    · exact Or.inl he
    · exact Or.inr hb
  · rintro (he | hb)
    · exact Or.inr (Or.inl he)
    · rcases lt_trichotomy b a with hl | he | hg
      · exact Or.inl ⟨hb,hl⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ⟨hb,hg⟩)

private def sortDistinct (l : List ℕ) : List ℕ := l.foldl insertCanonical []

private theorem sortDistinct_invariant (l init : List ℕ) (h : init.Pairwise (· < ·)) :
    (l.foldl insertCanonical init).Pairwise (· < ·) ∧
      (l.foldl insertCanonical init).toFinset = init.toFinset ∪ l.toFinset := by
  induction l generalizing init with
  | nil => simpa using h
  | cons a tail ih =>
    rw [List.foldl_cons]
    obtain ⟨hp,he⟩ := ih (insertCanonical init a) (insertCanonical_pairwise init a h)
    refine ⟨hp,?_⟩
    rw [he,insertCanonical_finset,List.toFinset_cons]
    ext b
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

private theorem sortDistinct_eq (l : List ℕ) : sortDistinct l = l.toFinset.sort (· ≤ ·) := by
  obtain ⟨hStrict,he⟩ := sortDistinct_invariant l [] List.Pairwise.nil
  change (sortDistinct l).Pairwise (· < ·) at hStrict
  have hf : (sortDistinct l).toFinset = l.toFinset := by simpa only [sortDistinct,List.toFinset_nil,Finset.empty_union] using he
  have hn : (sortDistinct l).Nodup := hStrict.imp (fun h => Nat.ne_of_lt h)
  rw [← hf]
  exact ((List.toFinset_sort (· ≤ ·) hn).2 (hStrict.imp Nat.le_of_lt)).symm

private theorem encNatList_append_length (a b : List ℕ) :
    (enc (a++b)).length = (enc a).length + (enc b).length := by
  change (encodeList enc (a++b)).length = (encodeList enc a).length + (encodeList enc b).length
  rw [EncodedList.append,List.length_append]

private theorem encNatList_insert_bound (l : List ℕ) (a : ℕ) :
    (enc (insertCanonical l a)).length ≤ (enc l).length + (2*(enc a).length+1) := by
  have hFilter : (enc (l.filter fun b => b < a)).length + (enc (l.filter fun b => a < b)).length ≤ (enc l).length := by
    induction l with
    | nil => rfl
    | cons b bs ih =>
      change (encodeList enc (bs.filter fun b => b < a)).length +
        (encodeList enc (bs.filter fun b => a < b)).length ≤ (encodeList enc bs).length at ih
      change (encodeList enc ((b::bs).filter fun b => b < a)).length +
        (encodeList enc ((b::bs).filter fun b => a < b)).length ≤ (encodeList enc (b::bs)).length
      by_cases hl : b < a <;> by_cases hg : a < b
      · omega
      all_goals simp only [List.filter_cons,hl,hg,decide_true,decide_false,if_true,if_neg Bool.false_ne_true,
        EncodedList.cons_length]
      all_goals exact by omega
  rw [insertCanonical,encNatList_append_length]
  change (encodeList enc (l.filter fun b => b < a)).length +
    (encodeList enc (l.filter fun b => a < b)).length ≤ (encodeList enc l).length at hFilter
  change (encodeList enc (l.filter fun b => b < a)).length +
    (encodeList enc (a::l.filter fun b => a < b)).length ≤ _
  rw [EncodedList.cons_length]
  change _ ≤ (encodeList enc l).length + _
  exact by omega

private theorem insertCanonical_poly : Poly (fun p : List ℕ × ℕ => insertCanonical p.1 p.2) := by
  have hLo : Poly (fun p : List ℕ × ℕ => p.1.filter fun b => b < p.2) :=
    Poly.list_filter (f := fun p b => decide (b < p.2)) (by fun_prop) Poly.fst
  have hHi : Poly (fun p : List ℕ × ℕ => p.1.filter fun b => p.2 < b) :=
    Poly.list_filter (f := fun p b => decide (p.2 < b)) (by fun_prop) Poly.fst
  exact Poly.comp Poly.list_append (Poly.pair hLo (Poly.comp Poly.list_cons (Poly.pair Poly.snd hHi)))

private theorem sortDistinct_poly : Poly sortDistinct := by
  let fold := insertCanonical_poly.program.listFoldLinear (0 : ℕ) 1 (fun l a => by
    simpa only [one_mul] using encNatList_insert_bound l a)
  have hi : Poly (fun l : List ℕ => (l,([] : List ℕ))) := by fun_prop
  exact ⟨hi.program.comp fold⟩

private theorem canonicalSet_decBin_poly : Poly decBin := by
  refine ⟨poly_wordValue.program.congr _ (fun w => ?_)⟩
  symm
  induction w with
  | nil => rfl
  | cons a as ih =>
    change Nat.bit a (decBin as) = a.toNat+2*Word.value as
    rw [ih]
    cases a <;> simp [Nat.bit,Nat.add_comm]

/-- Normalize any accepted or malformed PPS set wire to the published sorted
and duplicate-free representation of its decoded set. -/
def canonicalSetWire (w : Str) : Str :=
  BeyondDS.tup ((sortDistinct ((BeyondDS.untup w).map decBin)).map encBin)

theorem canonicalSetWire_eq (w : Str) : canonicalSetWire w = encSet (decSet w) := by
  simp only [canonicalSetWire,sortDistinct_eq,encSet,decSet]

theorem canonicalSetWire_poly : Poly canonicalSetWire := by
  have hWords := Poly.list_map (f := fun (_ : Str) (w : Str) => decBin w)
    (Poly.comp canonicalSet_decBin_poly Poly.snd) untupleBits_poly
  have hSort := Poly.comp sortDistinct_poly hWords
  have hEncoded := Poly.list_map (f := fun (_ : Str) (n : ℕ) => encBin n)
    (Poly.comp poly_binaryDigits Poly.snd) hSort
  exact Poly.comp (f := BeyondDS.tup) tupleBits_poly hEncoded

end PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace PPSLattice

private def bitPairEq (p : Bool × Bool) : Bool := if p.1 then p.2 else !p.2

private theorem bitPairEq_eq (p : Bool × Bool) : bitPairEq p = decide (p.1 = p.2) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private def agreeStep (z : Bool × (Bool × Bool)) : Bool := z.1 && bitPairEq z.2

private theorem agreeStep_poly : Poly agreeStep := by
  have hb : Poly bitPairEq := Poly.ite Poly.fst Poly.snd (Poly.comp Poly.bool_not Poly.snd)
  unfold agreeStep
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and
    (Poly.pair Poly.fst (Poly.comp (f := bitPairEq) hb Poly.snd))

private def agree (ps : List (Bool × Bool)) : Bool := ps.foldl (fun a p => agreeStep (a,p)) true

private theorem agree_poly : Poly agree := by
  let fold := agreeStep_poly.program.listFoldLinear ((false,false) : Bool × Bool) 0 (fun a p => by
    change (encodeBool (agreeStep (a,p))).length ≤ (encodeBool a).length + _
    simp [encodeBool])
  have start : Poly (fun ps : List (Bool × Bool) => (ps,true)) := by fun_prop
  exact ⟨start.program.comp fold⟩

private theorem agree_eq_all (ps : List (Bool × Bool)) (b : Bool) :
    ps.foldl (fun a p => agreeStep (a,p)) b = (b && ps.all bitPairEq) := by
  induction ps generalizing b with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,ih]
    simp only [agreeStep,List.all_cons,Bool.and_assoc]

private theorem allZip_eq {x y : Str} (h : x.length = y.length) :
    (x.zip y).all bitPairEq = decide (x = y) := by
  induction x generalizing y with
  | nil =>
    have : y = [] := by simpa using h.symm
    subst y
    rfl
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have he : x.length = y.length := by simpa using h
      simp [bitPairEq_eq,ih he]

/-- Exact equality of bit strings with a native polynomial-time program. -/
def nativeBitEquality (p : Str × Str) : Bool :=
  decide (p.1.length = p.2.length) && agree (p.1.zip p.2)

theorem nativeBitEquality_eq (x y : Str) : nativeBitEquality (x,y) = decide (x = y) := by
  unfold nativeBitEquality agree
  rw [agree_eq_all]
  by_cases hl : x.length = y.length
  · simp [hl,allZip_eq hl]
  · have hn : x ≠ y := fun he => hl (congrArg List.length he)
    simp [hl,hn]

theorem nativeBitEquality_poly : Poly nativeBitEquality := by
  have hLen : Poly (fun p : Str × Str => decide (p.1.length = p.2.length)) := by fun_prop
  unfold nativeBitEquality
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and
    (Poly.pair hLen (Poly.comp (f := agree) agree_poly Poly.list_zip))

end PPSLattice

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PPSLattice.ReactiveTape

private def field (w : Str) (i : ℕ) : Str := (BeyondDS.untup w).getD i []

private theorem field_poly (i : ℕ) : Poly (fun w : Str => field w i) :=
  Poly.list_getD_comp [] PPSLattice.untupleBits_poly (Automatic.Poly.const i)

/-- The shared opaque context used by ordinary skEnc, KGen and nonce rejection. -/
def samplerContext (lam N : ℕ) (crs msk nonce : Str) : Str :=
  BeyondDS.tup [encNat lam,encBin N,crs,msk,nonce]

def encRequest (ctx : Str) (i : ℕ) (mu : Str) : Str :=
  BeyondDS.tup [field ctx 0,field ctx 1,field ctx 2,field ctx 3,encBin i,mu]

def keyRequest (ctx raw : Str) : Str :=
  BeyondDS.tup [field ctx 0,field ctx 1,field ctx 2,field ctx 3,canonicalSetWire raw]

def nativeEncSampler (M : Str → Str) (p : ℕ[X]) : NativeEnc :=
  fun a => samplerFromTape M p (encRequest a.1 a.2.1 a.2.2.1,a.2.2.2)

def nativeKeySampler (M : Str → Str) (p : ℕ[X]) : NativeKey :=
  fun a => samplerFromTape M p (keyRequest a.1 a.2.1,a.2.2)

def nativeNonceReject : NativeReject := fun a =>
  nativeBitEquality (field a.2 0,field a.1 4)

private theorem encRequest_poly : Poly (fun a : Str × ℕ × Str => encRequest a.1 a.2.1 a.2.2) := by
  have h (i : ℕ) : Poly (fun a : Str × ℕ × Str => field a.1 i) := Poly.comp (field_poly i) Poly.fst
  have hCode := Poly.comp (f := encBin) poly_binaryDigits (show Poly (fun a : Str × ℕ × Str => a.2.1) by fun_prop)
  apply Poly.comp (f := BeyondDS.tup) PPSLattice.tupleBits_poly
  exact Poly.comp (f := fun a : Str × Str × Str × Str × Str × Str => [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2])
    (by fun_prop) (Poly.pair (h 0) (Poly.pair (h 1) (Poly.pair (h 2) (Poly.pair (h 3) (Poly.pair hCode (by fun_prop))))))

private theorem keyRequest_poly : Poly (fun a : Str × Str => keyRequest a.1 a.2) := by
  have h (i : ℕ) : Poly (fun a : Str × Str => field a.1 i) := Poly.comp (field_poly i) Poly.fst
  apply Poly.comp (f := BeyondDS.tup) PPSLattice.tupleBits_poly
  exact Poly.comp (f := fun a : Str × Str × Str × Str × Str => [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2])
    (by fun_prop) (Poly.pair (h 0) (Poly.pair (h 1) (Poly.pair (h 2) (Poly.pair (h 3)
      (Poly.comp canonicalSetWire_poly Poly.snd)))))

theorem nativeEncSampler_poly (M : Str → Str) (p : ℕ[X]) (hM : Poly M) : Poly (nativeEncSampler M p) := by
  unfold nativeEncSampler
  have hProj : Poly (fun a : Str × ℕ × Str × Str => (a.1,a.2.1,a.2.2.1)) := by fun_prop
  have hTape : Poly (fun a : Str × ℕ × Str × Str => a.2.2.2) := by fun_prop
  exact Poly.comp (f := samplerFromTape M p) (samplerFromTape_poly M hM p)
    (Poly.pair (Poly.comp (f := fun a : Str × ℕ × Str => encRequest a.1 a.2.1 a.2.2)
      encRequest_poly hProj) hTape)

theorem nativeKeySampler_poly (M : Str → Str) (p : ℕ[X]) (hM : Poly M) : Poly (nativeKeySampler M p) := by
  unfold nativeKeySampler
  have hProj : Poly (fun a : Str × Str × Str => (a.1,a.2.1)) := by fun_prop
  have hTape : Poly (fun a : Str × Str × Str => a.2.2) := by fun_prop
  exact Poly.comp (f := samplerFromTape M p) (samplerFromTape_poly M hM p)
    (Poly.pair (Poly.comp (f := fun a : Str × Str => keyRequest a.1 a.2)
      keyRequest_poly hProj) hTape)

theorem nativeNonceReject_poly : Poly nativeNonceReject := by
  unfold nativeNonceReject
  exact Poly.comp (f := nativeBitEquality) nativeBitEquality_poly
    (Poly.pair (Poly.comp (f := fun w => field w 0) (field_poly 0) Poly.snd)
      (Poly.comp (f := fun w => field w 4) (field_poly 4) Poly.fst))

private theorem tuple_five_field (a b c d e : Str) :
    BeyondDS.untup (BeyondDS.tup [a,b,c,d,e]) = [a,b,c,d,e] := BeyondDS.tuple_leftInverse _

theorem encRequest_eq (lam N : ℕ) (crs msk nonce : Str) (i : ℕ) (mu : Str) :
    encRequest (samplerContext lam N crs msk nonce) i mu =
      BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu] := by
  simp only [encRequest,samplerContext,field,tuple_five_field,List.getD_cons_zero,List.getD_cons_succ]

theorem keyRequest_eq (lam N : ℕ) (crs msk nonce raw : Str) :
    keyRequest (samplerContext lam N crs msk nonce) raw =
      BeyondDS.tup [encNat lam,encBin N,crs,msk,encSet (decSet raw)] := by
  simp only [keyRequest,samplerContext,field,tuple_five_field,List.getD_cons_zero,List.getD_cons_succ,canonicalSetWire_eq]

theorem nativeNonceReject_eq (lam N : ℕ) (crs msk nonce ct : Str) :
    nativeNonceReject (samplerContext lam N crs msk nonce,ct) = decide (ciphertextNonce ct = nonce) := by
  simp only [nativeNonceReject,nativeBitEquality_eq,samplerContext,field,tuple_five_field,
    List.getD_cons_zero,List.getD_cons_succ,ciphertextNonce]
  rfl

theorem nativeEncSampler_law (M : Str → Str) (p : ℕ[X])
    (lam N : ℕ) (crs msk nonce : Str) (i : ℕ) (mu : Str) (coins : ℕ)
    (hCoins : p.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu]).length ≤ coins) :
    (AvgPHETH.uniformDist coins).map (fun tape => nativeEncSampler M p (samplerContext lam N crs msk nonce,i,mu,tape)) =
      (AvgPHETH.uniformDist (p.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu]).length)).map
        (fun tape => M (BeyondDS.tup [BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu],tape])) := by
  simp only [nativeEncSampler,encRequest_eq]
  exact samplerFromTape_law M p _ coins hCoins

theorem nativeKeySampler_law (M : Str → Str) (p : ℕ[X])
    (lam N : ℕ) (crs msk nonce raw : Str) (coins : ℕ)
    (hCoins : p.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encSet (decSet raw)]).length ≤ coins) :
    (AvgPHETH.uniformDist coins).map (fun tape => nativeKeySampler M p (samplerContext lam N crs msk nonce,raw,tape)) =
      (AvgPHETH.uniformDist (p.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encSet (decSet raw)]).length)).map
        (fun tape => M (BeyondDS.tup [BeyondDS.tup [encNat lam,encBin N,crs,msk,encSet (decSet raw)],tape])) := by
  simp only [nativeKeySampler,keyRequest_eq]
  exact samplerFromTape_law M p _ coins hCoins

end PPSLattice.ReactiveTape
end FILE_Hybrid56ReplayRuntime

section FILE_NativePPSBudgets

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice.ReactiveTape

private noncomputable def rawBound {f : Str → Str} (h : Poly f) : ℕ[X] :=
  ((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).sizeBound

private theorem rawBound_ok {f : Str → Str} (h : Poly f) (w : Str) :
    (f w).length ≤ (rawBound h).eval w.length :=
  ((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).length_bound w

private theorem eval_mono (p : ℕ[X]) {i j : ℕ} (h : i ≤ j) : p.eval i ≤ p.eval j :=
  polynomial_eval_mono p h

private theorem field_lengths (lam N : ℕ) (crs msk nonce : Str) :
    let n := (samplerContext lam N crs msk nonce).length
    lam ≤ n ∧ (encBin N).length ≤ n ∧ crs.length ≤ n ∧ msk.length ≤ n := by
  dsimp only [samplerContext]
  rw [BeyondDS.tup_length_eq]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    add_zero,encNat,List.length_append,List.length_replicate]
  omega

private theorem encBin_len_le_of_le {i N : ℕ} (h : i ≤ N) : (encBin i).length ≤ (encBin N).length := by
  simpa only [encBin,← Nat.size_eq_bits_len] using Nat.size_le_size h

private theorem encBin_le_count (i : ℕ) : (encBin i).length ≤ i+1 := by
  rw [encBin,Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  exact (show i < 2^i from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ i))

private theorem encRequest_length_le (lam N : ℕ) (crs msk nonce : Str) (i : ℕ) (mu : Str)
    (hi : i ≤ N) (hmu : mu.length = lam) :
    let ctx := samplerContext lam N crs msk nonce
    (encRequest ctx i mu).length ≤ (12*X+14 : ℕ[X]).eval ctx.length := by
  dsimp only
  rw [encRequest_eq,BeyondDS.tup_length_eq]
  simp only [eval_add,eval_mul,eval_X,eval_ofNat,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.length_cons,List.length_nil,add_zero,encNat,List.length_append,List.length_replicate]
  obtain ⟨hl,hN,hC,hM⟩ := field_lengths lam N crs msk nonce
  have hI := encBin_len_le_of_le hi
  omega

private theorem keyRequest_length_le (A : RestrictedDec.Adversary) (lam N : ℕ)
    (crs msk nonce raw : Str) (h : raw.length ≤ A.p.eval lam) :
    let ctx := samplerContext lam N crs msk nonce
    let q := rawBound canonicalSetWire_poly
    (keyRequest ctx raw).length ≤ (8*X+2*(q.comp A.p)+12 : ℕ[X]).eval ctx.length := by
  dsimp only
  rw [keyRequest_eq,← canonicalSetWire_eq,BeyondDS.tup_length_eq]
  simp only [eval_add,eval_mul,eval_X,eval_ofNat,eval_comp,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.length_cons,List.length_nil,add_zero,encNat,List.length_append,List.length_replicate]
  obtain ⟨hl,hN,hC,hM⟩ := field_lengths lam N crs msk nonce
  have hSet := (rawBound_ok canonicalSetWire_poly raw).trans
    (eval_mono (rawBound canonicalSetWire_poly) (h.trans (eval_mono A.p hl)))
  omega

/-- Polynomial resource bounds for the opened PPS step samplers. The bound
argument is just the total serialized replay context length. -/
noncomputable def replayAuxBudget (A : RestrictedDec.Adversary) (pEnc pKey : ℕ[X]) : ℕ[X] :=
  pEnc.comp (12*X+14) + pKey.comp (8*X+2*((rawBound canonicalSetWire_poly).comp A.p)+12)

/-- Current input, remaining activation count, and all finite ciphertexts fit
within this polynomial frame cap. -/
noncomputable def replayFrameBudget (A : RestrictedDec.Adversary) {M : Str → Str}
    (hM : Poly M) (pEnc : ℕ[X]) : ℕ[X] :=
  let output := (rawBound hM).comp ((2*X+2*pEnc+4).comp (12*X+14))
  4*A.p+2*output+8

theorem replayAuxBudget_enc (A : RestrictedDec.Adversary) (pEnc pKey : ℕ[X])
    (lam N : ℕ) (crs msk nonce : Str) (i : ℕ) (mu : Str) (hi : i ≤ N) (hmu : mu.length = lam) :
    let ctx := samplerContext lam N crs msk nonce
    pEnc.eval (encRequest ctx i mu).length ≤ (replayAuxBudget A pEnc pKey).eval ctx.length := by
  dsimp only
  rw [replayAuxBudget,eval_add,eval_comp]
  exact (eval_mono pEnc (encRequest_length_le lam N crs msk nonce i mu hi hmu)).trans (Nat.le_add_right _ _)

theorem replayAuxBudget_key (A : RestrictedDec.Adversary) (pEnc pKey : ℕ[X])
    (lam N : ℕ) (crs msk nonce raw : Str) (hraw : raw.length ≤ A.p.eval lam) :
    let ctx := samplerContext lam N crs msk nonce
    pKey.eval (keyRequest ctx raw).length ≤ (replayAuxBudget A pEnc pKey).eval ctx.length := by
  dsimp only
  rw [replayAuxBudget,eval_add,eval_comp,eval_comp]
  exact (eval_mono pKey (keyRequest_length_le A lam N crs msk nonce raw hraw)).trans (Nat.le_add_left _ _)

private theorem samplerOutput_bounds (M : Str → Str) (hM : Poly M) (pEnc : ℕ[X]) (code tape : Str) :
    (samplerFromTape M pEnc (code,tape)).length ≤
      ((rawBound hM).comp (2*X+2*pEnc+4)).eval code.length := by
  rw [eval_comp]
  unfold samplerFromTape
  refine (rawBound_ok hM _).trans (eval_mono (rawBound hM) ?_)
  rw [BeyondDS.tup_length_eq]
  simp only [eval_add,eval_mul,eval_X,eval_ofNat,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.length_cons,List.length_nil,add_zero]
  have h := List.length_take_le (pEnc.eval code.length) tape
  omega

theorem replayFrameBudget_bounds (A : RestrictedDec.Adversary) (M : Str → Str) (hM : Poly M) (pEnc : ℕ[X])
    (lam N : ℕ) (crs msk nonce : Str) (rem : ℕ) (t : Str)
    (hRem : rem ≤ A.p.eval lam) (hState : t.length ≤ A.p.eval lam) :
    let ctx := samplerContext lam N crs msk nonce
    let cap := (replayFrameBudget A hM pEnc).eval ctx.length
    (ppsFrame rem t []).length ≤ cap ∧
      ∀ i mu tape, i ≤ N → mu.length = lam →
        (ppsFrame rem t (nativeEncSampler M pEnc (ctx,i,mu,tape))).length ≤ cap := by
  let ctx := samplerContext lam N crs msk nonce
  let outPoly := (rawBound hM).comp ((2*X+2*pEnc+4).comp (12*X+14))
  let bound := (4*A.p+2*outPoly+8 : ℕ[X]).eval ctx.length
  have hParam := eval_mono A.p (field_lengths lam N crs msk nonce).1
  change A.p.eval lam ≤ A.p.eval ctx.length at hParam
  have hBin := (encBin_le_count rem).trans (Nat.add_le_add_right (hRem.trans hParam) 1)
  have hT := hState.trans hParam
  have support (inp : Str) (hInp : inp.length ≤ outPoly.eval ctx.length) :
      (ppsFrame rem t inp).length ≤ bound := by
    rw [ppsFrame,BeyondDS.tup_length_eq]
    simp only [bound,eval_add,eval_mul,eval_ofNat,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,List.length_cons,List.length_nil,add_zero]
    omega
  refine ⟨support [] (by simp),?_⟩
  intro i mu tape hi hmu
  apply support
  unfold nativeEncSampler
  rw [show outPoly.eval ctx.length = ((rawBound hM).comp (2*X+2*pEnc+4)).eval ((12*X+14 : ℕ[X]).eval ctx.length) by
    simp only [outPoly,eval_comp]]
  exact (samplerOutput_bounds M hM pEnc (encRequest ctx i mu) tape).trans
    (eval_mono _ (encRequest_length_le lam N crs msk nonce i mu hi hmu))

end PPSLattice.ReactiveTape

end FILE_NativePPSBudgets

section FILE_FinishedPPSReplay

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace PPSLattice.ReactiveTape

abbrev ReplayInput := Str × ℕ × ℕ × Str × Str × Str × Str × Str

/-- Build a bounded replay from the original adversary and the actual native
skEnc and KGen algorithms. Return the exact number of fair bits consumed. -/
def prepareReplay (A : RestrictedDec.Adversary) (auxBudget frameBudget : ℕ[X])
    (payload : Bool) (input : ReplayInput) : Str × Config × Frame :=
  let clock := input.1
  let N := input.2.1
  let istar := input.2.2.1
  let crs := input.2.2.2.1
  let msk := input.2.2.2.2.1
  let nonce := input.2.2.2.2.2.1
  let st := input.2.2.2.2.2.2.1
  let first := input.2.2.2.2.2.2.2
  let ctx := samplerContext clock.length N crs msk nonce
  let aux := List.replicate (auxBudget.eval ctx.length) false
  let cap := List.replicate (frameBudget.eval ctx.length) false
  let n := A.p.eval clock.length
  let fuel := List.replicate n false
  let coins := (fuel++aux++fuel)++[false]
  (fuel, (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,cap,coins),
    (false,false,ppsFrame n st first))

def replayCoins (stage : Str × Config × Frame) : ℕ := stage.1.length*stage.2.1.2.2.length+1

def finishReplay (A : RestrictedDec.Adversary) (Menc Mkey : Str → Str)
    (pEnc pKey : ℕ[X]) (stage : Str × Config × Frame) (coins : Str) : Bool :=
  run (nativeStep A (nativeEncSampler Menc pEnc) (nativeKeySampler Mkey pKey) nativeNonceReject)
    (stage.1,stage.2.1,stage.2.2,coins.take (replayCoins stage))

/-- One sufficiently long fair tape produces the exact PPS continuation when
both efficient algorithms themselves have exact finite-tape laws. -/
theorem finishReplay_law (A : RestrictedDec.Adversary) (E : PPS)
    (Menc Mkey : Str → Str) (pEnc pKey : ℕ[X]) (he : Poly Menc)
    (hEnc : ∀ lam N crs msk i mu, E.skEnc lam N crs msk i mu =
      (AvgPHETH.uniformDist (pEnc.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu]).length)).map
        (fun v => Menc (BeyondDS.tup [BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu],v])))
    (hKey : ∀ lam N crs msk S, E.kgen lam N crs msk S =
      (AvgPHETH.uniformDist (pKey.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encSet S]).length)).map
        (fun v => Mkey (BeyondDS.tup [BeyondDS.tup [encNat lam,encBin N,crs,msk,encSet S],v])))
    (payload : Bool) (clock : Str) (N istar : ℕ) (crs msk nonce st input : Str) (available : ℕ)
    (hEnough : replayCoins (prepareReplay A (replayAuxBudget A pEnc pKey) (replayFrameBudget A he pEnc)
      payload (clock,N,istar,crs,msk,nonce,st,input)) ≤ available) :
    let stage := prepareReplay A (replayAuxBudget A pEnc pKey) (replayFrameBudget A he pEnc)
      payload (clock,N,istar,crs,msk,nonce,st,input)
    (AvgPHETH.uniformDist available).map (finishReplay A Menc Mkey pEnc pKey stage) =
      ppsRunAbortQuery E A clock.length N crs msk istar payload
        (fun ct => decide (ciphertextNonce ct = nonce)) (A.p.eval clock.length) st input := by
  dsimp only
  let lam := clock.length
  let ctx := samplerContext lam N crs msk nonce
  let e := nativeEncSampler Menc pEnc
  let k := nativeKeySampler Mkey pKey
  let frame := List.replicate ((replayFrameBudget A he pEnc).eval ctx.length) false
  let aux := List.replicate ((replayAuxBudget A pEnc pKey).eval ctx.length) false
  let fuel := List.replicate (A.p.eval lam) false
  let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
    frame,List.replicate (A.p.eval lam + aux.length + A.p.eval lam + 1) false)
  have hTape : (fuel++aux++fuel)++[false] = cfg.2.2 := by
    rw [← show List.replicate 1 false = [false] from rfl]
    simp only [fuel,cfg,aux,List.length_replicate,List.replicate_append_replicate]
  have hStage : prepareReplay A (replayAuxBudget A pEnc pKey) (replayFrameBudget A he pEnc)
      payload (clock,N,istar,crs,msk,nonce,st,input) =
      (fuel,cfg,(false,false,ppsFrame fuel.length st input)) := by
    change (fuel,(nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,frame,(fuel++aux++fuel)++[false]),
      (false,false,ppsFrame (A.p.eval lam) st input)) = _
    have hf : fuel.length = A.p.eval lam := List.length_replicate
    rw [hf]
    exact congrArg (fun tape => (fuel,(nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,frame,tape),
      false,false,ppsFrame (A.p.eval lam) st input)) hTape
  rw [hStage] at hEnough ⊢
  change fuel.length*cfg.2.2.length+1 ≤ available at hEnough
  unfold finishReplay
  change (AvgPHETH.uniformDist available).map
    ((fun coins => run (nativeStep A e k nativeNonceReject) (fuel,cfg,(false,false,ppsFrame fuel.length st input),coins)) ∘
      List.take (fuel.length*cfg.2.2.length+1)) = _
  rw [← PMF.map_comp,uniformDist_take _ _ hEnough]
  have h := nativeReplay_approx_supported A E e k nativeNonceReject clock aux frame ctx crs msk N istar payload
    fuel st input 0
    (fun rem hR s hs => by
      simpa only [frame,List.length_replicate] using
        (replayFrameBudget_bounds A Menc he pEnc lam N crs msk nonce rem s (by simpa [fuel] using Nat.le_of_lt hR) hs).1)
    (fun rem hR s i mu v hs hi _ hm => by
      simpa only [frame,List.length_replicate] using
        (replayFrameBudget_bounds A Menc he pEnc lam N crs msk nonce rem s (by simpa [fuel] using Nat.le_of_lt hR) hs).2
        i mu v (Finset.mem_Icc.mp hi).2 hm)
    (fun i mu hi _ hm => by
      rw [nativeEncSampler_law Menc pEnc lam N crs msk nonce i mu aux.length]
      · rw [← hEnc lam N crs msk i mu]
        exact EventApprox.refl _ _
      · rw [← encRequest_eq lam N crs msk nonce i mu]
        simpa only [aux,List.length_replicate] using
          replayAuxBudget_enc A pEnc pKey lam N crs msk nonce i mu (Finset.mem_Icc.mp hi).2 hm)
    (fun raw hRaw _ _ => by
      rw [nativeKeySampler_law Mkey pKey lam N crs msk nonce raw aux.length]
      · rw [← hKey lam N crs msk (decSet raw)]
        exact EventApprox.refl _ _
      · rw [← keyRequest_eq lam N crs msk nonce raw]
        simpa only [aux,List.length_replicate] using replayAuxBudget_key A pEnc pKey lam N crs msk nonce raw hRaw)
  dsimp only at h
  ext b
  have hPair := h {b}
  simp only [PMF.toOuterMeasure_apply_singleton] at hPair
  exact le_antisymm
    (by simpa only [fuel,List.length_replicate,ctx,nativeNonceReject_eq,mul_zero,add_zero,cfg,lam] using hPair.1)
    (by simpa only [fuel,List.length_replicate,ctx,nativeNonceReject_eq,mul_zero,add_zero,cfg,lam] using hPair.2)

theorem replayCoins_poly : Poly replayCoins := by
  unfold replayCoins
  fun_prop

private theorem ppsFrame_poly : Poly (fun x : ℕ × Str × Str => ppsFrame x.1 x.2.1 x.2.2) := by
  unfold ppsFrame
  exact Poly.comp (f := BeyondDS.tup) tupleBits_poly
    (Poly.comp (f := fun p : Str × Str × Str => [p.1,p.2.1,p.2.2]) (by fun_prop)
      (Poly.pair (Poly.comp (f := encBin) poly_binaryDigits Poly.fst) Poly.snd))

private theorem packNativeContext_poly :
    Poly (fun x : Str × Str × Str × Str × Str × Str => nativeContext x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold nativeContext
  exact Poly.comp (f := BeyondDS.tup) tupleBits_poly (by fun_prop)

/-- The whole replay preprocessing uses only its input and fixed polynomial
clocks, including when supplied malformed native fields. -/
theorem prepareReplay_poly (A : RestrictedDec.Adversary) (auxBudget frameBudget : ℕ[X]) (payload : Bool) :
    Poly (prepareReplay A auxBudget frameBudget payload) := by
  let clock (x : ReplayInput) := x.1
  let nw (x : ReplayInput) := encBin x.2.1
  let iw (x : ReplayInput) := encBin x.2.2.1
  let initialCtx (x : ReplayInput) := samplerContext (clock x).length x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
  have hN : Poly nw := Poly.comp (f := encBin) poly_binaryDigits (show Poly (fun x : ReplayInput => x.2.1) by fun_prop)
  have hI : Poly iw := Poly.comp (f := encBin) poly_binaryDigits (show Poly (fun x : ReplayInput => x.2.2.1) by fun_prop)
  have hClock : Poly clock := Poly.fst
  have hCtx : Poly initialCtx := by
    unfold initialCtx samplerContext
    have hLam := Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly hClock
    have hRest : Poly (fun x : ReplayInput => (x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1)) := by fun_prop
    exact Poly.comp (f := BeyondDS.tup) tupleBits_poly
      (Poly.comp (f := fun p : Str × Str × Str × Str × Str => [p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2])
        (by fun_prop) (Poly.pair hLam (Poly.pair hN hRest)))
  have hFuel := Poly.comp (f := fun w : Str => List.replicate (A.p.eval w.length) false)
    (poly_falseClock_eval A.p) hClock
  have hAux := Poly.comp (f := fun w : Str => List.replicate (auxBudget.eval w.length) false)
    (poly_falseClock_eval auxBudget) hCtx
  have hCap := Poly.comp (f := fun w : Str => List.replicate (frameBudget.eval w.length) false)
    (poly_falseClock_eval frameBudget) hCtx
  have hConfig := Poly.comp packNativeContext_poly
    (Poly.pair hClock (Poly.pair hN (Poly.pair hI (Poly.pair (Automatic.Poly.const [payload]) (Poly.pair hAux hCtx)))))
  have hCoins := Poly.comp (f := fun x : Str × Str => (x.1++x.2++x.1)++[false]) (by fun_prop)
    (Poly.pair hFuel hAux)
  have hNum := Poly.comp (f := A.p.eval) (poly_eval_polynomial A.p) (Poly.comp Poly.list_length hClock)
  have hWire := Poly.comp ppsFrame_poly (Poly.pair hNum
    (show Poly (fun x : ReplayInput => (x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2)) by fun_prop))
  exact Poly.pair hFuel (Poly.pair (Poly.pair hConfig (Poly.pair hCap hCoins))
    (Poly.pair (Automatic.Poly.const false) (Poly.pair (Automatic.Poly.const false) hWire)))

theorem finishReplay_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (Menc Mkey : Str → Str) (pEnc pKey : ℕ[X]) (he : Poly Menc) (hk : Poly Mkey) :
    Poly (fun p : (Str × Config × Frame) × Str => finishReplay A Menc Mkey pEnc pKey p.1 p.2) := by
  have hf := nativeStep_poly A hA (nativeEncSampler Menc pEnc) (nativeEncSampler_poly Menc pEnc he)
    (nativeKeySampler Mkey pKey) (nativeKeySampler_poly Mkey pKey hk) nativeNonceReject nativeNonceReject_poly
  have ht := takeBits_poly
    (show Poly (Prod.snd : (Str × Config × Frame) × Str → Str) from Poly.snd)
    (Poly.comp (f := replayCoins) replayCoins_poly Poly.fst)
  unfold finishReplay
  exact Poly.comp (run_poly _ hf) (Poly.pair (show Poly (fun p : (Str × Config × Frame) × Str => p.1.1) by fun_prop)
    (Poly.pair (show Poly (fun p : (Str × Config × Frame) × Str => p.1.2.1) by fun_prop)
      (Poly.pair (show Poly (fun p : (Str × Config × Frame) × Str => p.1.2.2) by fun_prop) ht)))

end PPSLattice.ReactiveTape

end FILE_FinishedPPSReplay

section FILE_SEPRFFiniteFinish

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace PPSLattice

/-- Recover the garbled word using the available full SEPRF key, and mask it
at a prescribed challenge nonce. This applies to the finite skEnc sampler
after its independent nonce has been drawn. -/
def remaskAtNonce (F : SEPRF) (key target ct : Str) : Str :=
  let fields := BeyondDS.untup ct
  let oldNonce := fields.getD 0 []
  let oldWord := fields.getD 1 []
  xorStr (F.eval key target) (xorStr (F.eval key oldNonce) oldWord)

private theorem xor_left_cancel_checked (a b : Str) (h : b.length ≤ a.length) :
    xorStr a (xorStr a b) = b := by
  apply List.ext_getElem
  · simp [xorStr,Nat.min_eq_right h]
  · intro j ha hb
    simp only [xorStr,List.getElem_zipWith]
    cases a[j] <;> cases b[j] <;> rfl

private theorem replayKey_width (F : SEPRF) (hF : F.IsSEPRF) (lam L : ℕ)
    (hLam : 1 ≤ lam) (hL : 1 ≤ L) (nonce key : Str) (hNonce : nonce.length = lam)
    (branch : Bool) (hKey : key ∈ (replayKeys F lam branch L nonce).support) :
    ∀ t, t.length = lam → (F.eval key t).length = L := by
  cases branch
  · exact hF.1 lam L hLam hL key hKey
  · change key ∈ ((F.sim1 lam L nonce).bind fun eqKey =>
      (AvgPHETH.uniformDist L).bind (F.sim2 eqKey)).support at hKey
    obtain ⟨eqKey,hEq,hRest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hKey
    obtain ⟨y,hY,hK⟩ := (PMF.mem_support_bind_iff _ _ _).mp hRest
    exact (hF.2.1 lam L hLam hL nonce hNonce y (seprfFairLength hY) eqKey hEq key hK).2.2

/-- Sampling the original encryption and remasking it at the challenge nonce
has exactly the law of the ideal fixed-nonce secret challenge. -/
theorem remaskAtNonce_ideal (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (lam N i : ℕ) (hLam : 1 ≤ lam) (hi : i ∈ Finset.Icc 1 N)
    (crs gk key nonce mu : Str) (hnonce : nonce.length = lam) (hmu : mu.length = lam)
    (hgk : gk ∈ (G.setup lam (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N)).support)
    (branch : Bool) (hKey : key ∈ (replayKeys F lam branch (c46L P sC G lam N) nonce).support) :
    (((construction46 P K sC H F G).skEnc lam N crs (BeyondDS.tup [key,gk]) i mu).map
      (remaskAtNonce F key nonce)) =
      (ppsGarbCipherLaw P K G lam N crs gk i mu).map (xorStr (F.eval key nonce)) := by
  rw [construction46_skEnc_eq_garbLaw,PMF.map_bind]
  change _ = (ppsGarbCipherLaw P K G lam N crs gk i mu).bind
    (fun Ct => PMF.pure (xorStr (F.eval key nonce) Ct))
  apply key_bind_eq_on_support
  intro Ct hCt
  rw [PMF.map_comp]
  have hc := ppsGarbCipherLaw_support_length P c hP K sC hK G hG lam N hLam crs gk i mu hi hmu hgk Ct hCt
  have hN := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  have hW := construction46_garbled_width_pos P c hP K sC hK G hG lam N hLam hN
  have hLen := replayKey_width F hF lam (c46L P sC G lam N) hLam hW nonce key hnonce branch hKey
  let f (t : Str) := remaskAtNonce F key nonce (BeyondDS.tup [t,xorStr (F.eval key t) Ct])
  change (AvgPHETH.uniformDist lam).map f = _
  change (AvgPHETH.uniformDist lam).bind (fun t => PMF.pure (f t)) = _
  rw [← PMF.bind_const (AvgPHETH.uniformDist lam) (PMF.pure (xorStr (F.eval key nonce) Ct))]
  apply key_bind_eq_on_support
  intro t ht
  have hMask : Ct.length ≤ (F.eval key t).length := by rw [hc,hLen t (seprfFairLength ht)]
  simp only [f,remaskAtNonce,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
    xor_left_cancel_checked _ _ hMask]

end PPSLattice

end FILE_SEPRFFiniteFinish

section FILE_AbortSamplerApprox

open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace PPSLattice

private theorem abort_eventApprox_weaken {α : Type} {p q : PMF α} {ε δ : ℝ≥0∞}
    (h : EventApprox p q ε) (hδ : ε ≤ δ) : EventApprox p q δ := by
  intro s
  exact ⟨(h s).1.trans (add_le_add_right hδ _), (h s).2.trans (add_le_add_right hδ _)⟩

/-- Per-call error in the encryption or key law composes through the exact
nonce-aborting game, with one allowance per adversarial activation. -/
theorem ppsAbort_eventApprox (E E' : PPS) (A : RestrictedDec.Adversary) (lam N istar : ℕ)
    (crs msk : Str) (payload : Bool) (reject : Str → Bool) (ε : ℝ≥0∞)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = lam →
      EventApprox (E.skEnc lam N crs msk i mu) (E'.skEnc lam N crs msk i mu) ε)
    (hKey : ∀ S, S ⊆ Finset.Icc 1 N → ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) →
      EventApprox (E.kgen lam N crs msk S) (E'.kgen lam N crs msk S) ε)
    (fuel : ℕ) (s input : Str) :
    EventApprox (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel s input)
      (ppsRunAbortQuery E' A lam N crs msk istar payload reject fuel s input) (fuel*ε) := by
  induction fuel generalizing s input with
  | zero => exact EventApprox.refl _ _
  | succ fuel ih =>
    simp only [ppsRunAbortQuery]
    apply EventApprox.bind_kernel
    intro r
    have hGap : ((fuel+1 : ℕ) : ℝ≥0∞)*ε = ε+(fuel : ℝ≥0∞)*ε := by
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    cases decPMove r.2 with
    | guess b => exact EventApprox.refl _ _
    | query i mu =>
      by_cases ha : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos ha,hGap]
        apply (hEnc i mu ha.1 ha.2.1 ha.2.2).bind
        intro ct
        by_cases hr : reject ct = true
        · simp only [if_pos hr]
          exact EventApprox.refl _ _
        · simp only [if_neg hr]
          exact ih r.1 ct
      · simp only [if_neg ha,hGap]
        exact abort_eventApprox_weaken (ih r.1 []) (by rw [add_comm]; exact le_self_add)
    | setS S =>
      by_cases ha : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos ha,hGap]
        exact abort_eventApprox_weaken ((hKey S ha.1 ha.2).bind_input _) le_self_add
      · simp only [if_neg ha]
        exact EventApprox.refl _ _

end PPSLattice

end FILE_AbortSamplerApprox

section FILE_SEPRFSchemeReplay

open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

/-- Replay a PPS challenge using the supplied scheme's own setup, encryption,
and key-generation algorithms. Secret challenges reuse ordinary skEnc. -/
noncomputable def ppsSeprfFinishWith (E : PPS) (F : SEPRF) (G : Garb)
    (s ell L : ℕ) (payload secret : Bool) (A : RestrictedDec.Adversary) (lam N istar : ℕ)
    (state key nonce muA : Str) : PMF Bool :=
  (E.gsetup lam N).bind fun crs =>
    (G.setup lam s ell).bind fun gk =>
      let msk := BeyondDS.tup [key,gk]
      let mu := if payload then PMF.pure muA else AvgPHETH.uniformDist lam
      let challenge := if secret then
        (mu.bind (E.skEnc lam N crs msk istar)).map (remaskAtNonce F key nonce)
        else AvgPHETH.uniformDist L
      challenge.bind fun T =>
        ppsRunAbortQuery E A lam N crs msk istar payload
          (fun ct => decide (ciphertextNonce ct = nonce)) (A.p.eval lam) state
          (BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])

/-- The exact construction implements the ideal SEPRF replay using its
ordinary encrypter with the available full key. -/
theorem ppsSeprfFinishWith_eq_ideal (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (payload secret branch : Bool) (A : RestrictedDec.Adversary) (lam N istar : ℕ)
    (state key nonce muA move : Str) (hLam : 1 ≤ lam) (hi : istar ∈ Finset.Icc 1 N)
    (hNonce : nonce.length = lam) (hMu : payload = true → muA.length = lam)
    (hKey : key ∈ (replayKeys F lam branch (c46L P sC G lam N) nonce).support)
    (hN : decBin ((BeyondDS.untup move).getD 0 []) = N)
    (hI : decBin ((BeyondDS.untup move).getD 1 []) = istar)
    (hPayload : (BeyondDS.untup move).getD 2 [] = muA) :
    ppsSeprfFinishWith (construction46 P K sC H F G) F G
      (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N) (c46L P sC G lam N)
      payload secret A lam N istar state key nonce muA =
    ppsSeprfReplayFinish P K sC H F G payload secret A lam (BeyondDS.tup [state,move,nonce]) key := by
  unfold ppsSeprfFinishWith ppsSeprfReplayFinish
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,hN,hI,hPayload]
  congr 1
  funext crs
  apply key_bind_eq_on_support
  intro gk hGk
  simp only [runMiddleHybrid_fixedKey_eq_abort]
  cases secret
  · rfl
  · simp only [if_true,PMF.map_bind]
    congr 1
    apply key_bind_eq_on_support
    intro mu hm
    have hl : mu.length = lam := by
      cases payload
      · exact seprfFairLength hm
      · have he := (PMF.mem_support_pure_iff _ _).mp hm
        rw [he,hMu rfl]
    exact remaskAtNonce_ideal P c hP K sC hK H F hF G hG lam N istar hLam hi
      crs gk key nonce mu hNonce hl hGk branch hKey

/-- The finite implementation may replace setup and every ordinary encryption
and key draw in the SEPRF replay. The same supported-CRS pointwise bounds used
for the finite PPS scheme control the entire adaptive nonce-aborting game. -/
theorem ppsSeprfFinishWith_eventApprox (E E' : PPS) (F : SEPRF) (G : Garb)
    (s ell L : ℕ) (payload secret : Bool) (A : RestrictedDec.Adversary) (lam N istar : ℕ)
    (state key nonce muA : Str) (ε : ℝ≥0∞) (hi : istar ∈ Finset.Icc 1 N)
    (hMu : payload = true → muA.length = lam)
    (hSetup : EventApprox (E.gsetup lam N) (E'.gsetup lam N) ε)
    (hEnc : ∀ crs ∈ (E.gsetup lam N).support, ∀ gk, ∀ i mu, i ∈ Finset.Icc 1 N → mu.length = lam →
      EventApprox (E.skEnc lam N crs (BeyondDS.tup [key,gk]) i mu)
        (E'.skEnc lam N crs (BeyondDS.tup [key,gk]) i mu) ε)
    (hKey : ∀ crs ∈ (E.gsetup lam N).support, ∀ gk S, S ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) →
      EventApprox (E.kgen lam N crs (BeyondDS.tup [key,gk]) S)
        (E'.kgen lam N crs (BeyondDS.tup [key,gk]) S) ε) :
    EventApprox (ppsSeprfFinishWith E F G s ell L payload secret A lam N istar state key nonce muA)
      (ppsSeprfFinishWith E' F G s ell L payload secret A lam N istar state key nonce muA)
      ((A.p.eval lam+2 : ℕ)*ε) := by
  let mu := if payload then PMF.pure muA else AvgPHETH.uniformDist lam
  let challenge (source : PPS) (crs msk : Str) := if secret then
    (mu.bind (source.skEnc lam N crs msk istar)).map (remaskAtNonce F key nonce)
    else AvgPHETH.uniformDist L
  let full (source : PPS) (crs : Str) := (G.setup lam s ell).bind fun gk =>
    let msk := BeyondDS.tup [key,gk]
    (challenge source crs msk).bind fun T =>
      ppsRunAbortQuery source A lam N crs msk istar payload
        (fun ct => decide (ciphertextNonce ct = nonce)) (A.p.eval lam) state
        (BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])
  have hInner : EventApprox ((E.gsetup lam N).bind (full E)) ((E.gsetup lam N).bind (full E'))
      (ε+((A.p.eval lam : ℕ) : ℝ≥0∞)*ε) := by
    apply eventApprox_bind_support
    intro crs hC
    apply EventApprox.bind_kernel
    intro gk
    dsimp only
    have hCiph : EventApprox (challenge E crs (BeyondDS.tup [key,gk]))
        (challenge E' crs (BeyondDS.tup [key,gk])) ε := by
      cases secret
      · exact EventApprox.refl _ _
      · unfold challenge
        simp only [if_true]
        apply EventApprox.map
        apply eventApprox_bind_support
        intro m hm
        have hmL : m.length = lam := by
          cases payload
          · exact seprfFairLength hm
          · have h := (PMF.mem_support_pure_iff _ _).mp hm
            rw [h,hMu rfl]
        exact hEnc crs hC gk istar m hi hmL
    apply hCiph.bind
    intro T
    apply ppsAbort_eventApprox
    · exact fun i m him _ hm => hEnc crs hC gk i m him hm
    · exact hKey crs hC gk
  have hCost : (((A.p.eval lam+2 : ℕ) : ℝ≥0∞)*ε) = ε+((A.p.eval lam : ℕ) : ℝ≥0∞)*ε+ε := by
    push_cast
    rw [add_mul,two_mul]
    ac_rfl
  rw [hCost]
  exact hInner.trans (hSetup.bind_input (full E'))

end PPSLattice

end FILE_SEPRFSchemeReplay

section FILE_SEPRFFinishBoot

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice

open ReactiveTape

structure SeprfBootPrograms where
  dimensions : Str → Str
  width : Str → Str
  setup : Str → Str
  setupCoins : ℕ[X]
  garbling : Str → Str
  garblingCoins : ℕ[X]
  encrypt : Str → Str
  encryptCoins : ℕ[X]
  eval : Str → Str

abbrev SeprfFields := Str × Str × ℕ × ℕ × Str × Str × Str
abbrev SeprfBootTape := Str × Str × Str × Str

def bootField (w : Str) (i : ℕ) : Str := (BeyondDS.untup w).getD i []
private theorem bootField_poly (i : ℕ) : Poly (fun w : Str => bootField w i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

private theorem bootDecBin_poly : Poly decBin := by
  refine ⟨poly_wordValue.program.congr _ (fun w => ?_)⟩
  symm
  induction w with
  | nil => rfl
  | cons a as ih =>
    change Nat.bit a (decBin as) = a.toNat + 2 * Word.value as
    rw [ih]
    cases a <;> simp [Nat.bit, Nat.add_comm]

/-- Remove the terminating bit of the security clock and decode the preserved
first activation into the fields used by the finite PPS replay. -/
def decodeSeprfFields (x : Str × Str × Str) : SeprfFields :=
  let fs := BeyondDS.untup (bootField x.2.1 1)
  (x.1.drop 1,bootField x.2.1 0,decBin (fs.getD 0 []),decBin (fs.getD 1 []),
    fs.getD 2 [],bootField x.2.1 2,x.2.2)

theorem decodeSeprfFields_poly : Poly decodeSeprfFields := by
  have st : Poly (fun x : Str × Str × Str => x.2.1) := by fun_prop
  have hF (i : ℕ) : Poly (fun x : Str × Str × Str => bootField x.2.1 i) := Poly.comp (bootField_poly i) st
  have hM (i : ℕ) : Poly (fun x : Str × Str × Str => bootField (bootField x.2.1 1) i) :=
    Poly.comp (bootField_poly i) (hF 1)
  have hClock := dropBits_poly (Poly.fst (α:=Str) (β:=Str×Str)) (Automatic.Poly.const 1)
  exact Poly.pair hClock (Poly.pair (hF 0) (Poly.pair (Poly.comp (f := decBin) bootDecBin_poly (hM 0))
    (Poly.pair (Poly.comp (f := decBin) bootDecBin_poly (hM 1)) (Poly.pair (hM 2) (Poly.pair (hF 2) (by fun_prop))))))

private theorem xorWord_poly : Poly (fun x : Str × Str => xorStr x.1 x.2) := by
  let β := Bool × Bool
  have hX : Poly (fun a : β => xor a.1 a.2) := ⟨PolyProgram.boolXor⟩
  have hMap : Poly (fun x : Str × Str => (x.1.zip x.2).map (fun a : β => xor a.1 a.2)) :=
    Poly.list_map (f := fun (_ : Str × Str) (v : β) => xor v.1 v.2)
      (as := fun x : Str × Str => x.1.zip x.2) (Poly.comp (f := fun a : β => xor a.1 a.2) hX Poly.snd) Poly.list_zip
  refine ⟨hMap.program.congr _ ?_⟩
  rintro ⟨l,r⟩
  exact List.map_zip_eq_zipWith

private def bootRemask (eval : Str → Str) (key nonce ct : Str) : Str :=
  xorStr (eval (BeyondDS.tup [key,nonce]))
    (xorStr (eval (BeyondDS.tup [key,bootField ct 0])) (bootField ct 1))

private theorem bootRemask_eq (F : SEPRF) (eval : Str → Str)
    (h : ∀ k t, eval (BeyondDS.tup [k,t]) = F.eval k t) (key nonce ct : Str) :
    bootRemask eval key nonce ct = remaskAtNonce F key nonce ct := by
  simp only [bootRemask,bootField,remaskAtNonce,h]

private theorem bootRemask_poly (eval : Str → Str) (he : Poly eval) :
    Poly (fun a : Str × Str × Str => bootRemask eval a.1 a.2.1 a.2.2) := by
  have h1 : Poly (fun a : Str × Str × Str => [a.1,a.2.1]) := by fun_prop
  have h2 : Poly (fun a : Str × Str × Str => [a.1,bootField a.2.2 0]) :=
    Poly.comp (f := fun a : Str × Str => [a.1,a.2]) (by fun_prop)
      (Poly.pair Poly.fst (Poly.comp (bootField_poly 0) (by fun_prop)))
  have h3 : Poly (fun a : Str × Str × Str => bootField a.2.2 1) :=
    Poly.comp (bootField_poly 1) (by fun_prop)
  have hX₁ := Poly.comp (f := eval) he (Poly.comp (f := BeyondDS.tup) tupleBits_poly h1)
  have hX₂ := Poly.comp (f := eval) he (Poly.comp (f := BeyondDS.tup) tupleBits_poly h2)
  unfold bootRemask
  exact Poly.comp xorWord_poly (Poly.pair hX₁ (Poly.comp xorWord_poly (Poly.pair hX₂ h3)))

/-- Finite SEPRF replay prelude on four independent fair tapes. It uses the
same ordinary PPS finite encryptor and remasks the ciphertext at the selected nonce. -/
def bootSeprf (M : SeprfBootPrograms) (payload secret : Bool)
    (a : SeprfFields × SeprfBootTape) : ReplayInput :=
  let clock := a.1.1
  let st := a.1.2.1
  let N := a.1.2.2.1
  let i := a.1.2.2.2.1
  let message := a.1.2.2.2.2.1
  let nonce := a.1.2.2.2.2.2.1
  let key := a.1.2.2.2.2.2.2
  let parameters := BeyondDS.tup [encNat clock.length,encBin N]
  let dims := M.dimensions parameters
  let garbRequest := BeyondDS.tup [encNat clock.length,bootField dims 1,bootField dims 2]
  let crs := samplerFromTape M.setup M.setupCoins (parameters,a.2.1)
  let gk := samplerFromTape M.garbling M.garblingCoins (garbRequest,a.2.2.1)
  let msk := BeyondDS.tup [key,gk]
  let ctx := samplerContext clock.length N crs msk nonce
  let mu := if payload then message else a.2.2.2.1.take clock.length
  let T := if secret then
    bootRemask M.eval key nonce (nativeEncSampler M.encrypt M.encryptCoins (ctx,i,mu,a.2.2.2.2))
    else a.2.2.2.2.take ((M.width parameters).drop 1).length
  (clock,N,i,crs,msk,nonce,st,BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])

attribute [local fun_prop] bootField_poly takeBits_poly dropBits_poly tupleBits_poly untupleBits_poly
  encNatLength_poly poly_binaryDigits bootRemask_poly

theorem bootSeprf_poly (M : SeprfBootPrograms) (payload secret : Bool)
    (hd : Poly M.dimensions) (hw : Poly M.width) (hs : Poly M.setup) (hg : Poly M.garbling)
    (he : Poly M.encrypt) (hv : Poly M.eval) : Poly (bootSeprf M payload secret) := by
  let clock (a : (SeprfFields × SeprfBootTape)) := a.1.1
  let st (a : (SeprfFields × SeprfBootTape)) := a.1.2.1
  let pop (a : (SeprfFields × SeprfBootTape)) := a.1.2.2.1
  let idx (a : (SeprfFields × SeprfBootTape)) := a.1.2.2.2.1
  let message (a : (SeprfFields × SeprfBootTape)) := a.1.2.2.2.2.1
  let nonce (a : (SeprfFields × SeprfBootTape)) := a.1.2.2.2.2.2.1
  let key (a : (SeprfFields × SeprfBootTape)) := a.1.2.2.2.2.2.2
  let pcode (a : (SeprfFields × SeprfBootTape)) := BeyondDS.tup [encNat (clock a).length,encBin (pop a)]
  let gcode (a : (SeprfFields × SeprfBootTape)) := BeyondDS.tup [encNat (clock a).length,
    bootField (M.dimensions (pcode a)) 1,bootField (M.dimensions (pcode a)) 2]
  let crs (a : (SeprfFields × SeprfBootTape)) := samplerFromTape M.setup M.setupCoins (pcode a,a.2.1)
  let gk (a : (SeprfFields × SeprfBootTape)) := samplerFromTape M.garbling M.garblingCoins (gcode a,a.2.2.1)
  let msk (a : (SeprfFields × SeprfBootTape)) := BeyondDS.tup [key a,gk a]
  let ctx (a : (SeprfFields × SeprfBootTape)) := samplerContext (clock a).length (pop a) (crs a) (msk a) (nonce a)
  let mu (a : (SeprfFields × SeprfBootTape)) := if payload then message a else a.2.2.2.1.take (clock a).length
  let word (a : (SeprfFields × SeprfBootTape)) := if secret then
    bootRemask M.eval (key a) (nonce a) (nativeEncSampler M.encrypt M.encryptCoins (ctx a,idx a,mu a,a.2.2.2.2))
    else a.2.2.2.2.take ((M.width (pcode a)).drop 1).length
  change Poly (fun a : (SeprfFields × SeprfBootTape) =>
    (clock a,pop a,idx a,crs a,msk a,nonce a,st a,BeyondDS.tup [crs a,BeyondDS.tup [nonce a,word a]]))
  have hClock : Poly clock := by unfold clock; fun_prop
  have hSt : Poly st := by unfold st; fun_prop
  have hPop : Poly pop := by unfold pop; fun_prop
  have hIdx : Poly idx := by unfold idx; fun_prop
  have hMsg : Poly message := by unfold message; fun_prop
  have hNonce : Poly nonce := by unfold nonce; fun_prop
  have hKey : Poly key := by unfold key; fun_prop
  have hEncPop := Poly.comp (f := encBin) poly_binaryDigits hPop
  have hEncClock := Poly.comp encNatLength_poly hClock
  have hP : Poly pcode := by unfold pcode; fun_prop
  have hL := Poly.comp Poly.list_length hClock
  have hD := Poly.comp hd hP
  have hGCode : Poly gcode := by
    unfold gcode
    exact Poly.comp tupleBits_poly (Poly.comp
      (f := fun a : Str × Str × Str => [a.1,a.2.1,a.2.2]) (by fun_prop)
      (Poly.pair (Poly.comp encNatLength_poly hClock)
        (Poly.pair (Poly.comp (bootField_poly 1) hD) (Poly.comp (bootField_poly 2) hD))))
  have hCrs : Poly crs := Poly.comp (samplerFromTape_poly M.setup hs M.setupCoins) (Poly.pair hP (by fun_prop))
  have hGk : Poly gk := Poly.comp (samplerFromTape_poly M.garbling hg M.garblingCoins) (Poly.pair hGCode (by fun_prop))
  have hMsk : Poly msk := by unfold msk; fun_prop
  have hCtx : Poly ctx := by unfold ctx samplerContext; fun_prop
  have hMu : Poly mu := by
    unfold mu
    cases payload
    · simpa only [Bool.false_eq_true, if_false] using takeBits_poly (by fun_prop : Poly (fun a : (SeprfFields × SeprfBootTape) => a.2.2.2.1)) hL
    · simpa only [if_true] using hMsg
  have hE : Poly (fun a : (SeprfFields × SeprfBootTape) => nativeEncSampler M.encrypt M.encryptCoins (ctx a,idx a,mu a,a.2.2.2.2)) :=
    Poly.comp (f := fun x => nativeEncSampler M.encrypt M.encryptCoins x)
      (nativeEncSampler_poly M.encrypt M.encryptCoins he) (Poly.pair hCtx (Poly.pair hIdx (Poly.pair hMu (by fun_prop))))
  have hWord : Poly word := by
    unfold word
    cases secret
    · simp only [Bool.false_eq_true, if_false]
      exact takeBits_poly (by fun_prop) (Poly.comp Poly.list_length (dropBits_poly (Poly.comp hw hP) (Automatic.Poly.const 1)))
    · simp only [if_true]
      exact Poly.comp (bootRemask_poly M.eval hv) (Poly.pair hKey (Poly.pair hNonce hE))
  fun_prop

end PPSLattice

namespace PPSLattice

open ReactiveTape

/-- Independent finite tapes for setup, the garbling key, a mode-game message,
and the challenge word implement the actual PPS prelude. -/
theorem bootSeprf_law {β : Type} (M : SeprfBootPrograms)
    (E : PPS) (F : SEPRF) (G : Garb) (payload secret : Bool)
    (clock st : Str) (N istar s ell out L : ℕ) (message nonce key : Str) (B : ℕ)
    (hDims : M.dimensions (BeyondDS.tup [encNat clock.length,encBin N]) =
      BeyondDS.tup [encNat clock.length,encNat s,encNat ell,encNat out])
    (hWidth : ((M.width (BeyondDS.tup [encNat clock.length,encBin N])).drop 1).length = L)
    (hEval : ∀ k t, M.eval (BeyondDS.tup [k,t]) = F.eval k t)
    (hSetup : let x := BeyondDS.tup [encNat clock.length,encBin N]
      E.gsetup clock.length N =
        (AvgPHETH.uniformDist (M.setupCoins.eval x.length)).map (fun r => M.setup (BeyondDS.tup [x,r])))
    (hGarb : let x := BeyondDS.tup [encNat clock.length,encNat s,encNat ell]
      G.setup clock.length s ell =
        (AvgPHETH.uniformDist (M.garblingCoins.eval x.length)).map (fun r => M.garbling (BeyondDS.tup [x,r])))
    (hEnc : ∀ crs msk m, let x := BeyondDS.tup [encNat clock.length,encBin N,crs,msk,encBin istar,m]
      E.skEnc clock.length N crs msk istar m =
        (AvgPHETH.uniformDist (M.encryptCoins.eval x.length)).map (fun r => M.encrypt (BeyondDS.tup [x,r])))
    (hSetupB : M.setupCoins.eval (BeyondDS.tup [encNat clock.length,encBin N]).length ≤ B)
    (hGarbB : M.garblingCoins.eval (BeyondDS.tup [encNat clock.length,encNat s,encNat ell]).length ≤ B)
    (hEncB : ∀ crs ∈ (E.gsetup clock.length N).support, ∀ gk ∈ (G.setup clock.length s ell).support,
      ∀ m, m.length ≤ max clock.length message.length →
      M.encryptCoins.eval (BeyondDS.tup
        [encNat clock.length,encBin N,crs,BeyondDS.tup [key,gk],encBin istar,m]).length ≤ B)
    (hMsgB : clock.length ≤ B) (hWordB : L ≤ B) (k : ReplayInput → PMF β) :
    (AvgPHETH.uniformDist B).bind (fun u =>
      (AvgPHETH.uniformDist B).bind (fun v =>
        (AvgPHETH.uniformDist B).bind (fun w =>
          (AvgPHETH.uniformDist B).bind (fun z =>
            k (bootSeprf M payload secret ((clock,st,N,istar,message,nonce,key),(u,v,w,z))))))) =
    (E.gsetup clock.length N).bind (fun crs =>
      (G.setup clock.length s ell).bind (fun gk =>
        let msk := BeyondDS.tup [key,gk]
        let draw := if payload then PMF.pure message else AvgPHETH.uniformDist clock.length
        let challenge := if secret then
          (draw.bind (E.skEnc clock.length N crs msk istar)).map (remaskAtNonce F key nonce)
          else AvgPHETH.uniformDist L
        challenge.bind (fun T => k (clock,N,istar,crs,msk,nonce,st,
          BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])))) := by
  dsimp only at hSetup hGarb hEnc
  unfold bootSeprf
  simp only [bootRemask_eq F M.eval hEval, hDims, hWidth, bootField, BeyondDS.untup_tup_checked,
    List.getD_cons_zero,List.getD_cons_succ]
  have hSetupTape := (samplerFromTape_law M.setup M.setupCoins _ B hSetupB).trans hSetup.symm
  have hGarbTape := (samplerFromTape_law M.garbling M.garblingCoins _ B hGarbB).trans hGarb.symm
  simp only [← hSetupTape, ← hGarbTape, PMF.bind_map, Function.comp_def]
  apply key_bind_eq_on_support
  intro setupCoins hSetupCoins
  apply key_bind_eq_on_support
  intro garbCoins hGarbCoins
  let crs := samplerFromTape M.setup M.setupCoins (BeyondDS.tup [encNat clock.length,encBin N],setupCoins)
  let gk := samplerFromTape M.garbling M.garblingCoins
    (BeyondDS.tup [encNat clock.length,encNat s,encNat ell],garbCoins)
  have hcrs : crs ∈ (E.gsetup clock.length N).support := by
    rw [← hSetupTape]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨setupCoins,hSetupCoins,rfl⟩
  have hgk : gk ∈ (G.setup clock.length s ell).support := by
    rw [← hGarbTape]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨garbCoins,hGarbCoins,rfl⟩
  let msk := BeyondDS.tup [key,gk]
  let ctx := samplerContext clock.length N crs msk nonce
  let out (T : Str) := k (clock,N,istar,crs,msk,nonce,st,BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])
  have hPrivate (m : Str) (hm : m.length ≤ max clock.length message.length) :
      (AvgPHETH.uniformDist B).bind (fun z =>
        out (remaskAtNonce F key nonce (nativeEncSampler M.encrypt M.encryptCoins (ctx,istar,m,z)))) =
      (E.skEnc clock.length N crs msk istar m).bind (fun ct => out (remaskAtNonce F key nonce ct)) := by
    have hNative := nativeEncSampler_law M.encrypt M.encryptCoins clock.length N crs msk nonce istar m B
      (hEncB crs hcrs gk hgk m hm)
    rw [← hNative.trans (hEnc crs msk m).symm, PMF.bind_map]
    rfl
  cases secret
  · simp only [Bool.false_eq_true,if_false]
    change (AvgPHETH.uniformDist B).bind (fun _ => (AvgPHETH.uniformDist B).bind (out ∘ List.take L)) =
      (AvgPHETH.uniformDist L).bind out
    rw [PMF.bind_const, ← PMF.bind_map, uniformDist_take _ _ hWordB]
  · simp only [if_true,PMF.bind_map,PMF.bind_bind,Function.comp_def]
    cases payload
    · simp only [Bool.false_eq_true, if_false]
      change (AvgPHETH.uniformDist B).bind (fun w => (AvgPHETH.uniformDist B).bind (fun z =>
        out (remaskAtNonce F key nonce (nativeEncSampler M.encrypt M.encryptCoins
          (ctx,istar,w.take clock.length,z))))) = _
      simp only [← uniformDist_take clock.length B hMsgB,PMF.bind_map,Function.comp_def]
      apply key_bind_eq_on_support
      intro w hw
      apply hPrivate
      exact (List.length_take_le _ _).trans (le_max_left _ _)
    · simp only [if_true,PMF.pure_bind]
      change (AvgPHETH.uniformDist B).bind (fun _ => (AvgPHETH.uniformDist B).bind (fun z =>
        out (remaskAtNonce F key nonce (nativeEncSampler M.encrypt M.encryptCoins (ctx,istar,message,z))))) = _
      rw [PMF.bind_const]
      exact hPrivate message (le_max_right _ _)

end PPSLattice

end FILE_SEPRFFinishBoot

section FILE_SEPRFFinishBounds

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace PPSLattice

open ReactiveTape

theorem pptSampler_support_bound {ι : Type} (code : ι → Str) (law : ι → PMF Str)
    (h : PPTSampler code law) : ∃ p : ℕ[X], ∀ a w, w ∈ (law a).support → w.length ≤ p.eval (code a).length := by
  obtain ⟨run,coins,bound,_,hLaw,hBound⟩ := pptSampler_fixedTape
    PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable code law h
  refine ⟨bound,?_⟩
  intro a w hw
  rw [← hLaw a (coins.eval (code a).length) le_rfl] at hw
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  exact hBound (code a) r

/-- Both ordinary and equivocated keys have a single polynomial support
bound in the public dimensions and nonce length. -/
theorem replayKeys_support_bound (F : SEPRF) (hF : F.Efficient) :
    ∃ p : ℕ[X], ∀ lam L nonce world key,
      key ∈ (replayKeys F lam world L nonce).support →
      key.length ≤ p.eval (lam+L+nonce.length) := by
  obtain ⟨bSetup,hSetup⟩ := pptSampler_support_bound _ _ hF.1
  obtain ⟨bSim₁,hSim₁⟩ := pptSampler_support_bound _ _ hF.2.2.1
  obtain ⟨bSim₂,hSim₂⟩ := pptSampler_support_bound _ _ hF.2.2.2
  let pub : ℕ[X] := 2*X+10
  let sec : ℕ[X] := 2*(bSim₁.comp pub+X+2)
  refine ⟨bSetup.comp pub+bSim₂.comp sec,?_⟩
  intro lam L nonce world key hk
  let z := lam+L+nonce.length
  have hPub : pub.eval z = 2*z+10 := by simp [pub]
  have hSec : sec.eval z = 2*(bSim₁.eval (pub.eval z)+z+2) := by simp [sec, Polynomial.eval_comp]
  simp only [Polynomial.eval_add,Polynomial.eval_comp]
  cases world
  · have hB : (BeyondDS.tup [encNat lam,encNat L]).length ≤ pub.eval z := by
      rw [hPub,BeyondDS.tup_length_eq]
      simp [encNat,z]
      omega
    unfold replayKeys at hk
    simp only [Bool.false_eq_true,if_false] at hk
    exact ((hSetup (lam,L) key hk).trans (polynomial_eval_mono _ hB)).trans (Nat.le_add_right _ _)
  · simp only [replayKeys,if_true,equivocatedKeyLaw] at hk
    obtain ⟨s,hs,ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp hk
    obtain ⟨w,hw,hk'⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    have hW := seprfFairLength hw
    have hB : (BeyondDS.tup [encNat lam,encNat L,nonce]).length ≤ pub.eval z := by
      rw [hPub,BeyondDS.tup_length_eq]
      simp [encNat,z]
      omega
    have hS := (hSim₁ (lam,L,nonce) s hs).trans (polynomial_eval_mono bSim₁ hB)
    have hT : (BeyondDS.tup [s,w]).length ≤ sec.eval z := by
      rw [hSec,BeyondDS.tup_length_eq]
      simp [hW,z]
      change s.length ≤ bSim₁.eval (pub.eval (lam+L+nonce.length)) at hS
      omega
    exact ((hSim₂ (s,w) key hk').trans (polynomial_eval_mono _ hT)).trans (Nat.le_add_left _ _)

end PPSLattice

namespace PPSLattice

/-- Recover the original move and the exact public parameters from any
well-formed supported first-stage transcript. -/
theorem replayStart_fields_supported (P : Params) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (r : Str × Str)
    (hr : r ∈ (ppsSeprfReplayStart P sC G payload A lam).support)
    (hWidth : 1 ≤ BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 [])) :
    ∃ st move nonce,
      r.1 = BeyondDS.tup [st,move,nonce] ∧
      r.2 = BeyondDS.tup [encNat (c46L P sC G lam (decBin ((BeyondDS.untup move).getD 0 []))),nonce] ∧
      st.length ≤ A.p.eval lam ∧ move.length ≤ A.p.eval lam ∧ nonce.length = lam ∧
      validReplay lam payload move ∧ (st,move) ∈ (A.activate lam [] (BeyondDS.tup [])).support := by
  unfold ppsSeprfReplayStart at hr
  obtain ⟨p,hp,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
  by_cases hValid : validReplay lam payload p.2
  · rw [if_pos hValid] at h
    obtain ⟨nonce,hNonce,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    have hp' : p.1.length ≤ A.p.eval lam ∧ p.2.length ≤ A.p.eval lam := by
      unfold RestrictedDec.Adversary.activate at hp
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      exact ⟨List.length_take_le _ _,List.length_take_le _ _⟩
    exact ⟨p.1,p.2,nonce,rfl,rfl,hp'.1,hp'.2,seprfFairLength hNonce,hValid,by simpa using hp⟩
  · rw [if_neg hValid] at h
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    exact False.elim ((by decide : ¬1 ≤ BeyondDS.decNat ((BeyondDS.untup ([] : Str)).getD 0 [])) hWidth)

end PPSLattice

end FILE_SEPRFFinishBounds

section FILE_SEPRFFinishReplay

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PPSLattice

open ReactiveTape

def replayTapeBlock (n j : ℕ) (tape : Str) : Str := (tape.drop (j*n)).take n

private theorem replayTapeBlock_poly (j : ℕ) :
    Poly (fun s : ℕ × Str => replayTapeBlock s.1 j s.2) := by
  have h := Poly.comp (f := fun q : ℕ × ℕ => q.1*q.2) Poly.nat_mul
    (Poly.pair (Automatic.Poly.const j) (Poly.fst (α:=ℕ) (β:=Str)))
  exact takeBits_poly (dropBits_poly Poly.snd h) Poly.fst

private theorem replayTapeBlock_first (n : ℕ) (a b : Str) (ha : a.length = n) :
    replayTapeBlock n 0 (a++b) = a := by
  simp [replayTapeBlock,List.take_left' ha]

private theorem replayTapeBlock_next (n j : ℕ) (a b : Str) (ha : a.length = n) :
    replayTapeBlock n (j+1) (a++b) = replayTapeBlock n j b := by
  unfold replayTapeBlock
  rw [Nat.add_mul, one_mul, add_comm (j*n), ← List.drop_drop, List.drop_left' ha]

theorem uniformSplit_bind {α : Type} (a b : ℕ) (f : Str → PMF α) :
    (AvgPHETH.uniformDist (a+b)).bind f =
      (AvgPHETH.uniformDist a).bind (fun u => (AvgPHETH.uniformDist b).bind (fun v => f (u++v))) := by
  rw [← FiniteCoins.uniformDist_bind_append,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def]

theorem uniformFiveBlocks_map {α : Type} (n : ℕ) (f : Str → Str → Str → Str → Str → α) :
    (AvgPHETH.uniformDist (5*n)).map (fun w =>
      f (replayTapeBlock n 0 w) (replayTapeBlock n 1 w) (replayTapeBlock n 2 w)
        (replayTapeBlock n 3 w) (replayTapeBlock n 4 w)) =
      (AvgPHETH.uniformDist n).bind (fun u =>
        (AvgPHETH.uniformDist n).bind (fun v =>
          (AvgPHETH.uniformDist n).bind (fun w =>
            (AvgPHETH.uniformDist n).bind (fun z => (AvgPHETH.uniformDist n).map (f u v w z))))) := by
  rw [show 5*n = n + (n + (n + (n+n))) by omega, ← PMF.bind_pure_comp]
  rw [uniformSplit_bind]
  apply key_bind_eq_on_support
  intro u hu
  have hU := seprfFairLength hu
  simp only [Function.comp_def,replayTapeBlock_first n u _ hU,replayTapeBlock_next n _ u _ hU]
  rw [uniformSplit_bind]
  apply key_bind_eq_on_support
  intro v hv
  have hV := seprfFairLength hv
  simp only [replayTapeBlock_first n v _ hV,replayTapeBlock_next n _ v _ hV]
  rw [uniformSplit_bind]
  apply key_bind_eq_on_support
  intro w hw
  have hW := seprfFairLength hw
  simp only [replayTapeBlock_first n w _ hW,replayTapeBlock_next n _ w _ hW]
  rw [uniformSplit_bind]
  apply key_bind_eq_on_support
  intro z hz
  have hZ := seprfFairLength hz
  simp only [replayTapeBlock_first n z _ hZ,replayTapeBlock_next n _ z _ hZ,← PMF.bind_pure_comp]
  apply key_bind_eq_on_support
  intro t ht
  have hT := seprfFairLength ht
  simp only [replayTapeBlock,List.take_of_length_le hT.le,zero_mul,List.drop_zero]
  rfl

/-- Finish the active key-challenge experiment from its retained first move
and the externally supplied key. All five coin blocks have a public bound. -/
def finiteSeprfFinish (A : RestrictedDec.Adversary) (M : SeprfBootPrograms)
    (Mkey : Str → Str) (pKey aux frame budget : ℕ[X]) (payload secret : Bool)
    (x : Str × Str × Str × Str) : Bool :=
  let f := decodeSeprfFields (x.1,x.2.1,x.2.2.1)
  let n := budget.eval f.1.length
  let t := fun j => replayTapeBlock n j x.2.2.2
  let input := bootSeprf M payload secret (f,t 0,t 1,t 2,t 3)
  finishReplay A M.encrypt Mkey M.encryptCoins pKey (prepareReplay A aux frame payload input) (t 4)

theorem finiteSeprfFinish_poly (A : RestrictedDec.Adversary) (hA : Poly A.f) (M : SeprfBootPrograms)
    (Mkey : Str → Str) (hKey : Poly Mkey) (pKey aux frame budget : ℕ[X]) (payload secret : Bool)
    (hBoot : Poly (bootSeprf M payload secret)) (hEnc : Poly M.encrypt) :
    Poly (finiteSeprfFinish A M Mkey pKey aux frame budget payload secret) := by
  let fields (x : Str × Str × Str × Str) := decodeSeprfFields (x.1,x.2.1,x.2.2.1)
  let n (x : Str × Str × Str × Str) := budget.eval (fields x).1.length
  let block (j : ℕ) (x : Str × Str × Str × Str) := replayTapeBlock (n x) j x.2.2.2
  have hFields : Poly fields := Poly.comp decodeSeprfFields_poly (by fun_prop)
  have hN : Poly n := Poly.comp (poly_eval_polynomial budget) (Poly.comp Poly.list_length (Poly.comp Poly.fst hFields))
  have hBlock (j : ℕ) : Poly (block j) := Poly.comp (replayTapeBlock_poly j) (Poly.pair hN (by fun_prop))
  have hInput := Poly.comp hBoot (Poly.pair hFields (Poly.pair (hBlock 0) (Poly.pair (hBlock 1)
    (Poly.pair (hBlock 2) (hBlock 3)))))
  unfold finiteSeprfFinish
  exact Poly.comp (finishReplay_poly A hA M.encrypt Mkey M.encryptCoins pKey hEnc hKey)
    (Poly.pair (Poly.comp (prepareReplay_poly A aux frame payload) hInput) (hBlock 4))

end PPSLattice

namespace PPSLattice

open ReactiveTape

private theorem replayTapeBlock_prefix (w : Str) (n j : ℕ) (hj : j < 5) :
    replayTapeBlock n j (w.take (5*n)) = replayTapeBlock n j w := by
  have h : (j+1)*n ≤ 5*n := Nat.mul_le_mul_right n (by omega)
  rw [Nat.add_mul,one_mul] at h
  simp only [replayTapeBlock,List.drop_take,List.take_take]
  rw [Nat.min_eq_left (show n ≤ 5*n-j*n by omega)]

/-- Taking an allocated prefix leaves all five replay blocks unchanged. -/
theorem finiteSeprfFinish_tape (A : RestrictedDec.Adversary) (M : SeprfBootPrograms)
    (Mkey : Str → Str) (pKey aux frame budget : ℕ[X]) (payload secret : Bool)
    (lam cap : ℕ) (state key : Str) (hCap : 5*budget.eval lam ≤ cap) :
    (AvgPHETH.uniformDist cap).map (fun w =>
      finiteSeprfFinish A M Mkey pKey aux frame budget payload secret (encNat lam,state,key,w)) =
    (AvgPHETH.uniformDist (5*budget.eval lam)).map (fun w =>
      finiteSeprfFinish A M Mkey pKey aux frame budget payload secret (encNat lam,state,key,w)) := by
  let g := fun w => finiteSeprfFinish A M Mkey pKey aux frame budget payload secret (encNat lam,state,key,w)
  have h (w : Str) : g ((List.take (5*budget.eval lam)) w) = g w := by
    have hL : (decodeSeprfFields (encNat lam,state,key)).1.length = lam := by simp [decodeSeprfFields,encNat]
    simp only [g,finiteSeprfFinish,hL,replayTapeBlock_prefix _ _ 0 (by decide),
      replayTapeBlock_prefix _ _ 1 (by decide),replayTapeBlock_prefix _ _ 2 (by decide),
      replayTapeBlock_prefix _ _ 3 (by decide),replayTapeBlock_prefix _ _ 4 (by decide)]
  rw [← uniformDist_take _ _ hCap,PMF.map_comp]
  exact congrArg (fun f => (AvgPHETH.uniformDist cap).map f) (funext h).symm

/-- Pair the exact finite prelude with the checked adaptive continuation.
The prelude takes four independent tapes and the replay takes the fifth. -/
theorem finiteSeprfFinish_law (A : RestrictedDec.Adversary) (M : SeprfBootPrograms)
    (E : PPS) (F : SEPRF) (G : Garb) (Mkey : Str → Str) (pKey budget : ℕ[X])
    (hEncPoly : Poly M.encrypt) (payload secret : Bool) (lam N i s ell L : ℕ)
    (wire st nonce mu key : Str)
    (hWire : decodeSeprfFields (encNat lam,wire,key) = ((encNat lam).drop 1,st,N,i,mu,nonce,key))
    (hBoot : ∀ k : ReplayInput → PMF Bool,
      let B := budget.eval lam
      (AvgPHETH.uniformDist B).bind (fun u =>
        (AvgPHETH.uniformDist B).bind (fun v =>
          (AvgPHETH.uniformDist B).bind (fun w =>
            (AvgPHETH.uniformDist B).bind (fun z =>
              k (bootSeprf M payload secret (((encNat lam).drop 1,st,N,i,mu,nonce,key),(u,v,w,z))))))) =
      (E.gsetup lam N).bind (fun crs =>
        (G.setup lam s ell).bind (fun gk =>
          let msk := BeyondDS.tup [key,gk]
          let draw := if payload then PMF.pure mu else AvgPHETH.uniformDist lam
          let challenge := if secret then
            (draw.bind (E.skEnc lam N crs msk i)).map (remaskAtNonce F key nonce)
            else AvgPHETH.uniformDist L
          challenge.bind (fun T => k ((encNat lam).drop 1,N,i,crs,msk,nonce,st,
            BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])))))
    (hEnc : ∀ l N crs msk i mu, E.skEnc l N crs msk i mu =
      (AvgPHETH.uniformDist (M.encryptCoins.eval (BeyondDS.tup [encNat l,encBin N,crs,msk,encBin i,mu]).length)).map
        (fun v => M.encrypt (BeyondDS.tup [BeyondDS.tup [encNat l,encBin N,crs,msk,encBin i,mu],v])))
    (hKey : ∀ l N crs msk S, E.kgen l N crs msk S =
      (AvgPHETH.uniformDist (pKey.eval (BeyondDS.tup [encNat l,encBin N,crs,msk,encSet S]).length)).map
        (fun v => Mkey (BeyondDS.tup [BeyondDS.tup [encNat l,encBin N,crs,msk,encSet S],v])))
    (hReplay : ∀ crs ∈ (E.gsetup lam N).support, ∀ gk ∈ (G.setup lam s ell).support, ∀ T,
      replayCoins (prepareReplay A (replayAuxBudget A M.encryptCoins pKey)
        (replayFrameBudget A hEncPoly M.encryptCoins) payload
        ((encNat lam).drop 1,N,i,crs,BeyondDS.tup [key,gk],nonce,st,
          BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])) ≤ budget.eval lam) :
    (AvgPHETH.uniformDist (5*budget.eval lam)).map (fun tape =>
      finiteSeprfFinish A M Mkey pKey (replayAuxBudget A M.encryptCoins pKey)
        (replayFrameBudget A hEncPoly M.encryptCoins) budget payload secret (encNat lam,wire,key,tape)) =
    ppsSeprfFinishWith E F G s ell L payload secret A lam N i st key nonce mu := by
  let B := budget.eval lam
  let clock := (encNat lam).drop 1
  have hClock : ((encNat lam).drop 1).length = lam := by simp [encNat]
  let k (x : ReplayInput) := (AvgPHETH.uniformDist B).map (finishReplay A M.encrypt Mkey M.encryptCoins pKey
    (prepareReplay A (replayAuxBudget A M.encryptCoins pKey) (replayFrameBudget A hEncPoly M.encryptCoins) payload x))
  let run (u v w z t : Str) := finishReplay A M.encrypt Mkey M.encryptCoins pKey
    (prepareReplay A (replayAuxBudget A M.encryptCoins pKey) (replayFrameBudget A hEncPoly M.encryptCoins) payload
      (bootSeprf M payload secret ((clock,st,N,i,mu,nonce,key),(u,v,w,z)))) t
  simp only [finiteSeprfFinish,hWire,hClock]
  rw [uniformFiveBlocks_map B run]
  change (AvgPHETH.uniformDist B).bind (fun u =>
    (AvgPHETH.uniformDist B).bind (fun v =>
      (AvgPHETH.uniformDist B).bind (fun w =>
        (AvgPHETH.uniformDist B).bind (fun z =>
          k (bootSeprf M payload secret ((clock,st,N,i,mu,nonce,key),(u,v,w,z))))))) = _
  rw [hBoot k]
  unfold ppsSeprfFinishWith
  apply key_bind_eq_on_support
  intro crs hcrs
  apply key_bind_eq_on_support
  intro gk hgk
  dsimp only
  apply key_bind_eq_on_support
  intro T _
  have hLaw := finishReplay_law A E M.encrypt Mkey M.encryptCoins pKey hEncPoly hEnc hKey payload clock
    N i crs (BeyondDS.tup [key,gk]) nonce st (BeyondDS.tup [crs,BeyondDS.tup [nonce,T]]) B
    (hReplay crs hcrs gk hgk T)
  simpa only [k,clock,hClock] using hLaw

end PPSLattice

end FILE_SEPRFFinishReplay

section FILE_SEPRFBudgetSizes

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

open ReactiveTape

/-- Simultaneously bound every finite finishing tape by the public
security parameter. The chosen population is measured in its binary code. -/
theorem seprfFinish_budget (A : RestrictedDec.Adversary) (M : SeprfBootPrograms)
    (pKey dims width keyBound crsBound garbBound : ℕ[X]) (hE : Poly M.encrypt) (payload : Bool) :
    ∃ B : ℕ[X], ∀ lam N i s ell L,
      (encBin N).length ≤ A.p.eval lam → i ≤ N →
      (encNat s).length ≤ dims.eval lam → (encNat ell).length ≤ dims.eval lam →
      L ≤ width.eval lam →
      ∀ (crs gk key nonce mu st T : Str),
        crs.length ≤ crsBound.eval lam → gk.length ≤ garbBound.eval lam →
        key.length ≤ keyBound.eval lam → nonce.length ≤ lam → mu.length ≤ lam+A.p.eval lam →
        let msk := BeyondDS.tup [key,gk]
        M.setupCoins.eval (BeyondDS.tup [encNat lam,encBin N]).length ≤ B.eval lam ∧
        M.garblingCoins.eval (BeyondDS.tup [encNat lam,encNat s,encNat ell]).length ≤ B.eval lam ∧
        M.encryptCoins.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu]).length ≤ B.eval lam ∧
        lam ≤ B.eval lam ∧ L ≤ B.eval lam ∧
        replayCoins (prepareReplay A (replayAuxBudget A M.encryptCoins pKey)
          (replayFrameBudget A hE M.encryptCoins) payload
          ((encNat lam).drop 1,N,i,crs,msk,nonce,st,BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])) ≤ B.eval lam := by
  let mskLen : ℕ[X] := 2*(keyBound+garbBound+2)
  let params : ℕ[X] := 2*(X+A.p+3)
  let garb : ℕ[X] := 2*(X+2*dims+4)
  let enc : ℕ[X] := 2*(2*X+3*A.p+crsBound+mskLen+7)
  let ctx : ℕ[X] := 2*(2*X+A.p+crsBound+mskLen+6)
  let aux := replayAuxBudget A M.encryptCoins pKey
  let run : ℕ[X] := A.p*(2*A.p+aux.comp ctx+1)+1
  let B := M.setupCoins.comp params + M.garblingCoins.comp garb + M.encryptCoins.comp enc + X + width + run
  refine ⟨B,?_⟩
  intro lam N i s ell L hN hi hs he hWidth crs gk key nonce mu st T hC hG hK hNonce hMu
  dsimp only
  let msk := BeyondDS.tup [key,gk]
  have hI : (encBin i).length ≤ A.p.eval lam := by
    apply le_trans ?_ hN
    simpa only [encBin,← Nat.size_eq_bits_len] using Nat.size_le_size hi
  have hMsk : msk.length ≤ mskLen.eval lam := by
    rw [show msk = BeyondDS.tup [key,gk] from rfl,BeyondDS.tup_length_eq]
    simp [mskLen]
    omega
  have hSetupLen : (BeyondDS.tup [encNat lam,encBin N]).length ≤ params.eval lam := by
    rw [BeyondDS.tup_length_eq]
    simp [params,encNat]
    omega
  have hGarbLen : (BeyondDS.tup [encNat lam,encNat s,encNat ell]).length ≤ garb.eval lam := by
    rw [BeyondDS.tup_length_eq]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      add_zero,eval_add,eval_mul,eval_ofNat,eval_X,garb,show (encNat lam).length = lam+1 by simp [encNat]]
    omega
  have hEncLen : (BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu]).length ≤ enc.eval lam := by
    rw [BeyondDS.tup_length_eq]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      add_zero,eval_add,eval_mul,eval_ofNat,eval_X,enc,show (encNat lam).length = lam+1 by simp [encNat]]
    omega
  have hCtxLen : (samplerContext lam N crs msk nonce).length ≤ ctx.eval lam := by
    rw [samplerContext,BeyondDS.tup_length_eq]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      add_zero,eval_add,eval_mul,eval_ofNat,eval_X,ctx,show (encNat lam).length = lam+1 by simp [encNat]]
    omega
  have hBudget : B.eval lam = M.setupCoins.eval (params.eval lam) + M.garblingCoins.eval (garb.eval lam) +
      M.encryptCoins.eval (enc.eval lam)+lam+width.eval lam+run.eval lam := by simp [B,eval_comp]
  have hSetup := polynomial_eval_mono M.setupCoins hSetupLen
  have hGarb := polynomial_eval_mono M.garblingCoins hGarbLen
  have hEnc := polynomial_eval_mono M.encryptCoins hEncLen
  have hAux := polynomial_eval_mono aux hCtxLen
  have hClock : ((encNat lam).drop 1).length = lam := by simp [encNat]
  have hReplay : replayCoins (prepareReplay A aux (replayFrameBudget A hE M.encryptCoins) payload
      ((encNat lam).drop 1,N,i,crs,msk,nonce,st,BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])) ≤ run.eval lam := by
    simp only [replayCoins,prepareReplay,List.length_replicate,List.length_append,List.length_cons,List.length_nil,
      hClock,run,eval_add,eval_mul,eval_ofNat,eval_comp,eval_one]
    rw [show 2*A.p.eval lam = A.p.eval lam + A.p.eval lam from two_mul _]
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    omega
  change _ ≤ B.eval lam ∧ _ ≤ B.eval lam ∧ M.encryptCoins.eval
    (BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu]).length ≤ B.eval lam ∧
    _ ≤ B.eval lam ∧ _ ≤ B.eval lam ∧ replayCoins (prepareReplay A aux (replayFrameBudget A hE M.encryptCoins) payload
      ((encNat lam).drop 1,N,i,crs,msk,nonce,st,BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])) ≤ B.eval lam
  rw [hBudget]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

end PPSLattice

end FILE_SEPRFBudgetSizes

section FILE_SEPRFPublicBounds

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

private noncomputable def replayOutputCap {f : Str → Str} (hf : Poly f) : ℕ[X] :=
  ((BooleanLists.packProgram.comp hf.program).comp BooleanLists.unpackProgram).sizeBound

private theorem replayOutputCap_sound {f : Str → Str} (hf : Poly f) (w : Str) :
    (f w).length ≤ (replayOutputCap hf).eval w.length :=
  ((BooleanLists.packProgram.comp hf.program).comp BooleanLists.unpackProgram).length_bound w

/-- The external key, finite setup outputs, and dimensions are all bounded
polynomially on supported populations. This remains true in either world. -/
theorem seprfPublic_bounds (A : RestrictedDec.Adversary) (M : SeprfBootPrograms)
    (E : PPS) (F : SEPRF) (G : Garb) (hE : E.Efficient) (hF : F.Efficient) (hG : G.Efficient)
    (hD : Poly M.dimensions) (hW : Poly M.width) :
    ∃ dim width key crs garb : ℕ[X], ∀ (lam N s ell out L : ℕ),
      let code := BeyondDS.tup [encNat lam,encBin N]
      (encBin N).length ≤ A.p.eval lam →
      M.dimensions code = BeyondDS.tup [encNat lam,encNat s,encNat ell,encNat out] →
      M.width code = encNat L →
      (encNat s).length ≤ dim.eval lam ∧ (encNat ell).length ≤ dim.eval lam ∧ L ≤ width.eval lam ∧
      (∀ c ∈ (E.gsetup lam N).support, c.length ≤ crs.eval lam) ∧
      (∀ b ∈ (G.setup lam s ell).support, b.length ≤ garb.eval lam) ∧
      (∀ nonce : Str, nonce.length = lam → ∀ world k,
        k ∈ (replayKeys F lam world L nonce).support → k.length ≤ key.eval lam) := by
  obtain ⟨capC,hC⟩ := pptSampler_support_bound _ _ hE.1
  obtain ⟨capG,hG'⟩ := pptSampler_support_bound _ _ hG.1
  obtain ⟨capK,hK⟩ := replayKeys_support_bound F hF
  let p : ℕ[X] := 2*(X+A.p+3)
  let dim := (replayOutputCap hD).comp p
  let width := (replayOutputCap hW).comp p
  let garbIn : ℕ[X] := 2*(X+2*dim+4)
  let keyIn : ℕ[X] := 2*X+width
  refine ⟨dim,width,capK.comp keyIn,capC.comp p,capG.comp garbIn,?_⟩
  intro lam N s ell out L code hN hd hw
  have hCode : code.length ≤ p.eval lam := by
    dsimp only [code]
    rw [BeyondDS.tup_length_eq]
    simp [p,encNat]
    omega
  have hDim := (replayOutputCap_sound hD code).trans
    (polynomial_eval_mono (replayOutputCap hD) hCode)
  have hWidth := (replayOutputCap_sound hW code).trans
    (polynomial_eval_mono (replayOutputCap hW) hCode)
  rw [hd] at hDim
  rw [hw] at hWidth
  have hFullDim : (BeyondDS.tup [encNat lam,encNat s,encNat ell,encNat out]).length ≤ dim.eval lam := by
    simpa only [dim,eval_comp] using hDim
  have hDimField (i : ℕ) :
      ((BeyondDS.untup (BeyondDS.tup [encNat lam,encNat s,encNat ell,encNat out])).getD i []).length ≤ dim.eval lam :=
    (BeyondDS.untup_field_length_le _ i).trans hFullDim
  have hs : (encNat s).length ≤ dim.eval lam := by simpa using hDimField 1
  have he : (encNat ell).length ≤ dim.eval lam := by simpa using hDimField 2
  have hL : L ≤ width.eval lam := by
    have : (encNat L).length ≤ width.eval lam := by simpa only [width,eval_comp] using hWidth
    simp [encNat] at this
    omega
  refine ⟨hs,he,hL,?_,?_,?_⟩
  · intro c hc
    exact (hC (lam,N) c hc).trans (by simpa only [eval_comp] using polynomial_eval_mono capC hCode)
  · intro b hb
    have hGIn : (BeyondDS.tup [encNat lam,encNat s,encNat ell]).length ≤ garbIn.eval lam := by
      rw [BeyondDS.tup_length_eq]
      simp only [garbIn,eval_mul,eval_add,eval_ofNat,eval_X,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        List.length_cons,List.length_nil,add_zero,show (encNat lam).length = lam+1 by simp [encNat]]
      omega
    exact (hG' (lam,s,ell) b hb).trans (by simpa only [eval_comp] using polynomial_eval_mono capG hGIn)
  · intro nonce hNonce world k hk
    have hI : lam+L+nonce.length ≤ keyIn.eval lam := by simp [keyIn,hNonce]; omega
    exact (hK lam L nonce world k hk).trans (by simpa only [eval_comp] using polynomial_eval_mono capK hI)

end PPSLattice

end FILE_SEPRFPublicBounds

section FILE_TwoStageNative

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice
namespace TwoStageNative

/-- The first activation selects the challenge and records a nonempty state.
The second reads the challenge response and returns one guess bit. -/
def machine (first : Str × Str → Str × Str) (second : Str × Str × Str × Str → Bool)
    (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let clock := fs.getD 0 []
  let state := fs.getD 1 []
  let reply := fs.getD 2 []
  let tape := fs.getD 3 []
  if state = [] then
    let out := first (clock,tape)
    BeyondDS.tup [out.1,out.2]
  else BeyondDS.tup [[],[second (clock,state,reply,tape)]]

def adversary (p : Polynomial ℕ) (first : Str × Str → Str × Str)
    (second : Str × Str × Str × Str → Bool) : RestrictedDec.Adversary :=
  ⟨machine first second,p⟩

attribute [local fun_prop] PPSLattice.untupleBits_poly PPSLattice.tupleBits_poly

theorem valid (p : Polynomial ℕ) (first : Str × Str → Str × Str)
    (second : Str × Str × Str × Str → Bool) (hf : Poly first) (hs : Poly second) :
    (adversary p first second).Valid := by
  suffices h : Poly (machine first second) from
    ⟨((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).stock⟩
  unfold machine
  dsimp only
  let field (k : ℕ) (w : Str) := (BeyondDS.untup w).getD k []
  have hfield (k : ℕ) : Poly (field k) :=
    Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const k)
  have hEmpty := Poly.comp (f := List.isEmpty) Poly.list_empty (hfield 1)
  have hCond : Poly (fun w : Str => decide (field 1 w = [])) :=
    ⟨hEmpty.program.congr _ (fun w => by cases field 1 w <;> rfl)⟩
  have hFirst : Poly (fun w : Str => first (field 0 w,field 3 w)) :=
    Poly.comp hf (Poly.pair (hfield 0) (hfield 3))
  have hSecond : Poly (fun w : Str => second (field 0 w,field 1 w,field 2 w,field 3 w)) :=
    Poly.comp hs (Poly.pair (hfield 0) (Poly.pair (hfield 1) (Poly.pair (hfield 2) (hfield 3))))
  have hFirstOut := Poly.comp (f := BeyondDS.tup) tupleBits_poly
    (Poly.comp (f := fun r : Str × Str => [r.1,r.2]) (by fun_prop) hFirst)
  have hSecondOut := Poly.comp (f := BeyondDS.tup) tupleBits_poly
    (Poly.comp (f := fun b : Bool => [[],[b]]) (by fun_prop) hSecond)
  exact Poly.ite_prop hCond hFirstOut hSecondOut

/-- Input tapes may have a polynomial budget larger than the program uses.
These bounds make the first activation's state and move clipping inert. -/
theorem activate_first (p : Polynomial ℕ) (first : Str × Str → Str × Str)
    (second : Str × Str × Str × Str → Bool) (lam : ℕ)
    (h : ∀ tape, tape.length = p.eval lam →
      (first (encNat lam,tape)).1.length ≤ p.eval lam ∧
      (first (encNat lam,tape)).2.length ≤ p.eval lam) :
    (adversary p first second).activate lam [] (BeyondDS.tup []) =
      (AvgPHETH.uniformDist (p.eval lam)).map (fun tape => first (encNat lam,tape)) := by
  unfold RestrictedDec.Adversary.activate AvgPHETH.uniformDist
  simp only [adversary,PMF.map_comp]
  congr 1
  funext coins
  obtain ⟨hState,hMove⟩ := h (List.ofFn coins) List.length_ofFn
  simp only [machine,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
    if_true,Function.comp_def]
  rw [List.take_of_length_le hState,List.take_of_length_le hMove]

/-- Once the recorded state is nonempty, the second activation has precisely
the law of the native finishing machine's output bit. -/
theorem activate_second (p : Polynomial ℕ) (first : Str × Str → Str × Str)
    (second : Str × Str × Str × Str → Bool) (lam : ℕ) (state reply : Str)
    (hState : state ≠ []) (hBudget : 1 ≤ p.eval lam) :
    (((adversary p first second).activate lam state reply).map fun out => out.2.headD false) =
      (AvgPHETH.uniformDist (p.eval lam)).map (fun tape => second (encNat lam,state,reply,tape)) := by
  unfold RestrictedDec.Adversary.activate AvgPHETH.uniformDist
  simp only [PMF.map_comp]
  congr 1
  funext coins
  have hLen (b : Bool) : ([b] : Str).length ≤ p.eval lam := hBudget
  simp only [adversary,machine,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
    if_neg hState,Function.comp_def,List.take_of_length_le (hLen _),List.headD_cons]

end TwoStageNative
end PPSLattice

end FILE_TwoStageNative

section FILE_SEPRFStartNative

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PPSLattice

private def replayPopulation (r : Str) : ℕ := decBin ((BeyondDS.untup r).getD 0 [])

/-- Encode the first SEPRF challenge and saved state, using a supplied native
algorithm for the public garbled length. The nonce consumes a separate prefix. -/
def seprfStartStep (A : RestrictedDec.Adversary) (widthCode : Str → Str) (payload : Bool)
    (a : Str × Str) : Str × Str :=
  let lam := (a.1.drop 1).length
  let r := reactiveStep A lam [] (BeyondDS.tup []) a.2
  let nonce := (a.2.drop (A.p.eval lam)).take lam
  if validReplay lam payload r.2 then
    (BeyondDS.tup [r.1,r.2,nonce], BeyondDS.tup [widthCode (BeyondDS.tup [a.1,encBin (replayPopulation r.2)]),nonce])
  else ([],[])

private theorem replayDecBin_poly : Poly decBin := by
  refine ⟨poly_wordValue.program.congr _ (fun w => ?_)⟩
  symm
  induction w with
  | nil => rfl
  | cons a as ih =>
    change Nat.bit a (decBin as) = a.toNat+2*Word.value as
    rw [ih]
    cases a <;> simp [Nat.bit, Nat.add_comm]

private theorem replayMoveField_poly (k : ℕ) : Poly (fun w : Str => (BeyondDS.untup w).getD k []) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const k)

private theorem replayValid_poly (payload : Bool) :
    Poly (fun p : ℕ × Str => decide (validReplay p.1 payload p.2)) := by
  have hField (k : ℕ) : Poly (fun p : ℕ × Str => (BeyondDS.untup p.2).getD k []) :=
    Poly.comp (replayMoveField_poly k) Poly.snd
  have hPop : Poly (fun p : ℕ × Str => decBin ((BeyondDS.untup p.2).getD 0 [])) :=
    Poly.comp replayDecBin_poly (hField 0)
  have hTarget : Poly (fun p : ℕ × Str => decBin ((BeyondDS.untup p.2).getD 1 [])) :=
    Poly.comp replayDecBin_poly (hField 1)
  have hSize : Poly (fun p : ℕ × Str => ((BeyondDS.untup p.2).getD 2 []).length) :=
    Poly.comp Poly.list_length (hField 2)
  let testWord (p : ℕ × ℕ × ℕ × ℕ) :=
    (decide (1 ≤ p.1) && decide (p.1 ≤ p.2.1)) &&
      (!payload || decide (p.2.2.1 = p.2.2.2))
  have test : Poly testWord := by unfold testWord; fun_prop
  have h := Poly.comp test (Poly.pair hTarget (Poly.pair hPop (Poly.pair hSize Poly.fst)))
  exact ⟨h.program.congr _ (fun a => by cases payload <;> simp [testWord,validReplay,Finset.mem_Icc])⟩

theorem seprfStartStep_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (widthCode : Str → Str) (hWidth : Poly widthCode) (payload : Bool) :
    Poly (seprfStartStep A widthCode payload) := by
  let clock (a : Str × Str) := a.1.drop 1
  let lam (a : Str × Str) := (clock a).length
  let first (a : Str × Str) := reactiveStep A (lam a) [] (BeyondDS.tup []) a.2
  let nonce (a : Str × Str) := (a.2.drop (A.p.eval (lam a))).take (lam a)
  have hc : Poly clock := dropBits_poly Poly.fst (Automatic.Poly.const 1)
  have hl : Poly lam := Poly.comp Poly.list_length hc
  have hp : Poly (fun a => A.p.eval (lam a)) := Poly.comp (poly_eval_polynomial A.p) hl
  have hFirst : Poly first := Poly.comp (reactiveStep_poly A hA)
    (Poly.pair hc (Poly.pair (Automatic.Poly.const ([] : Str))
      (Poly.pair (Automatic.Poly.const (BeyondDS.tup ([] : List Str))) Poly.snd)))
  have hState := Poly.comp Poly.fst hFirst
  have hMove := Poly.comp Poly.snd hFirst
  have hNonce : Poly nonce := takeBits_poly (dropBits_poly Poly.snd hp) hl
  have hValid := Poly.comp (replayValid_poly payload) (Poly.pair hl hMove)
  have hPopulation : Poly replayPopulation := by
    unfold replayPopulation
    exact Poly.comp (f := decBin) replayDecBin_poly (replayMoveField_poly 0)
  have hN : Poly (fun a => encBin (replayPopulation (first a).2)) :=
    Poly.comp poly_binaryDigits (Poly.comp hPopulation hMove)
  have hPublic := Poly.comp hWidth (Poly.comp tupleBits_poly
    (Poly.comp (f := fun x : Str × Str => [x.1,x.2]) (by fun_prop) (Poly.pair Poly.fst hN)))
  have hStateOut := Poly.comp tupleBits_poly (Poly.comp (f := fun x : Str × Str × Str => [x.1,x.2.1,x.2.2])
    (by fun_prop) (Poly.pair hState (Poly.pair hMove hNonce)))
  have hMoveOut := Poly.comp tupleBits_poly (Poly.comp (f := fun x : Str × Str => [x.1,x.2])
    (by fun_prop) (Poly.pair hPublic hNonce))
  exact Poly.ite_prop hValid (Poly.pair hStateOut hMoveOut) (Automatic.Poly.const ([],[]))

private theorem replayClock_len (lam : ℕ) : ((encNat lam).drop 1).length = lam := by
  simp [encNat]

/-- Exact first-round law. The other nonce bits are independent of the
original adversary's retained state and move. -/
theorem seprfStartStep_law (P : Params) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (G : Garb)
    (A : RestrictedDec.Adversary) (widthCode : Str → Str) (payload : Bool) (lam budget : ℕ)
    (hBudget : A.p.eval lam + lam ≤ budget)
    (hWidth : ∀ N ≥ 1, widthCode (BeyondDS.tup [encNat lam,encBin N]) = encNat (c46L P sC G lam N)) :
    (AvgPHETH.uniformDist budget).map (fun tape => seprfStartStep A widthCode payload (encNat lam,tape)) =
      ppsSeprfReplayStart P sC G payload A lam := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hBudget
  let n := A.p.eval lam
  let f (tape : Str) := reactiveStep A lam [] (BeyondDS.tup []) tape
  let frame (r : Str × Str) (nonce : Str) := if validReplay lam payload r.2 then
    (BeyondDS.tup [r.1,r.2,nonce],BeyondDS.tup [encNat (c46L P sC G lam (replayPopulation r.2)),nonce])
    else (([] : Str),([] : Str))
  have hStep (u v w : Str) (hu : u.length = n) (hv : v.length = lam) :
      seprfStartStep A widthCode payload (encNat lam, (u++v)++w) = frame (f u) v := by
    unfold seprfStartStep frame f
    simp only [replayClock_len]
    have ht : (((u++v)++w).take n) = u := by
      rw [List.append_assoc, List.take_left' hu]
    have hd : (((u++v)++w).drop n).take lam = v := by
      rw [List.append_assoc,List.drop_left' hu,List.take_left' hv]
    have hReact : reactiveStep A lam [] (BeyondDS.tup []) ((u++v)++w) =
        reactiveStep A lam [] (BeyondDS.tup []) u := by
      change List.length u = A.p.eval lam at hu
      change List.take (A.p.eval lam) ((u++v)++w) = u at ht
      simp only [reactiveStep,ht,List.take_of_length_le hu.le]
    rw [hReact,hd]
    split
    · rename_i hGood
      have htgt := (Finset.mem_Icc.mp hGood.1).1.trans (Finset.mem_Icc.mp hGood.1).2
      change 1 ≤ replayPopulation (reactiveStep A lam [] (BeyondDS.tup []) u).2 at htgt
      rw [hWidth _ htgt]
    · rfl
  rw [← FiniteCoins.uniformDist_bind_append (n+lam) extra,
    ← FiniteCoins.uniformDist_bind_append n lam]
  simp only [PMF.map_bind,PMF.bind_bind,PMF.map_comp,PMF.bind_map,Function.comp_def]
  unfold ppsSeprfReplayStart
  rw [← reactiveStep_uniform A lam n [] (BeyondDS.tup []) (le_rfl : A.p.eval lam ≤ n),PMF.bind_map]
  apply key_bind_eq_on_support
  intro u hu
  have hul := uniformDist_support_length n hu
  trans (AvgPHETH.uniformDist lam).bind fun v => PMF.pure (frame (f u) v)
  · apply key_bind_eq_on_support
    intro v hv
    have heq : (fun w : Str => seprfStartStep A widthCode payload (encNat lam,(u++v)++w)) =
        fun _ => frame (f u) v := funext fun w => hStep u v w hul (uniformDist_support_length lam hv)
    rw [heq]
    exact PMF.map_const _ _
  · change _ = if validReplay lam payload (f u).2 then
      (AvgPHETH.uniformDist lam).map (fun v =>
        (BeyondDS.tup [(f u).1,(f u).2,v],
          BeyondDS.tup [encNat (c46L P sC G lam (replayPopulation (f u).2)),v]))
      else PMF.pure ([],[])
    by_cases hh : validReplay lam payload (f u).2
    · simp only [frame,if_pos hh,PMF.map]
      rfl
    · simp only [frame,if_neg hh,PMF.bind_const]

end PPSLattice

end FILE_SEPRFStartNative

section FILE_SEPRFStartBudget

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace PPSLattice

/-- A single polynomial bounds both transmitted fields and the independent
nonce tape for the first adaptive SEPRF replay activation. -/
theorem seprfStartStep_budget (A : RestrictedDec.Adversary) (widthCode : Str → Str)
    (hWidth : PolyTimeComputable widthCode) (payload : Bool) :
    ∃ budget : Polynomial ℕ, ∀ lam, A.p.eval lam + lam ≤ budget.eval lam ∧
      1 ≤ budget.eval lam ∧ ∀ tape,
        (seprfStartStep A widthCode payload (encNat lam,tape)).1.length ≤ budget.eval lam ∧
        (seprfStartStep A widthCode payload (encNat lam,tape)).2.length ≤ budget.eval lam := by
  have hNative : PolyTimeOn (id : Str → Str) widthCode := ⟨widthCode,hWidth,fun _ => rfl⟩
  obtain ⟨d,hD⟩ := hNative.outputLength_le_pow_of_inputLength_le_pow (fun w => w.length+2) 1
    (fun _ => by omega) (fun _ => by simp)
  let z : Polynomial ℕ := 2*(X+A.p+4)
  let budget : Polynomial ℕ := 4*A.p+4*X+12+2*z^d
  refine ⟨budget,?_⟩
  intro lam
  have hZ : z.eval lam = 2*(lam+A.p.eval lam+4) := by simp [z]
  have hb : budget.eval lam = 4*(A.p.eval lam)+4*lam+12+2*(z.eval lam)^d := by simp [budget]
  rw [hb]
  refine ⟨by omega,by omega,?_⟩
  intro tape
  unfold seprfStartStep
  simp only [show ((encNat lam).drop 1).length = lam by simp [encNat]]
  let r := reactiveStep A lam [] (BeyondDS.tup []) tape
  let nonce := (tape.drop (A.p.eval lam)).take lam
  have hs : r.1.length ≤ A.p.eval lam := List.length_take_le _ _
  have hm : r.2.length ≤ A.p.eval lam := List.length_take_le _ _
  have ht : nonce.length ≤ lam := List.length_take_le _ _
  let N := decBin ((BeyondDS.untup r.2).getD 0 [])
  have hN : (encBin N).length ≤ A.p.eval lam := by
    rw [show N = Word.value ((BeyondDS.untup r.2).getD 0 []) from decBin_eq_wordValue _]
    exact (Word.bits_value_length _).trans ((BeyondDS.untup_field_length_le r.2 0).trans hm)
  let query := BeyondDS.tup [encNat lam,encBin N]
  have hlen : query.length+2 ≤ z.eval lam := by
    unfold query
    rw [BeyondDS.tup_length_eq,hZ]
    simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,
      add_zero,encNat,List.length_append,List.length_replicate]
    omega
  have hOut : (widthCode query).length ≤ (z.eval lam)^d :=
    (hD query).trans (Nat.pow_le_pow_left hlen _)
  split
  · constructor
    · rw [BeyondDS.tup_length_eq]
      simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero]
      change 2*(r.1.length + (r.2.length + nonce.length)+3) ≤ _
      omega
    · rw [BeyondDS.tup_length_eq]
      simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero]
      change 2*((widthCode query).length + nonce.length+2) ≤ _
      omega
  · simp

end PPSLattice

end FILE_SEPRFStartBudget

section FILE_SEPRFNativeAdapter

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice

/-- A syntactically valid SEPRF move produced by the ideal PPS first activation
always carries the saved original adversary state and nonce. -/
theorem seprfReplayStart_nonempty (P : Params) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (r : Str × Str)
    (hr : r ∈ (ppsSeprfReplayStart P sC G payload A lam).support)
    (hWidth : 1 ≤ BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 [])) : r.1 ≠ [] := by
  unfold ppsSeprfReplayStart at hr
  obtain ⟨p,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
  by_cases hValid : validReplay lam payload p.2
  · rw [if_pos hValid] at h
    obtain ⟨nonce,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    intro he
    have hLen := congrArg List.length he
    simp only [BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,add_zero] at hLen
    omega
  · rw [if_neg hValid] at h
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    exact False.elim ((by decide : ¬ 1 ≤ BeyondDS.decNat ((BeyondDS.untup ([] : Str)).getD 0 [])) hWidth)

/-- Compile the original first activation and any native second-stage sampler
into one valid uniform adversary. All externally supplied tape lengths are
bounded by one polynomial of the security parameter. -/
theorem pps_seprf_native_adversary (P : Params) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (widthCode : Str → Str) (hMachine : PolyTimeComputable widthCode) (hMachinePoly : Poly widthCode)
    (hWidthCode : ∀ lam ≥ 1, ∀ N ≥ 1,
      widthCode (BeyondDS.tup [encNat lam,encBin N]) = encNat (c46L P sC G lam N))
    (second : Str × Str × Str × Str → Bool) (hSecond : Poly second) (budget : Polynomial ℕ) :
    ∃ D : RestrictedDec.Adversary, D.Valid ∧ (∀ lam, budget.eval lam ≤ D.p.eval lam) ∧
      (∀ lam ≥ 1, D.activate lam [] (BeyondDS.tup []) = ppsSeprfReplayStart P sC G payload A lam) ∧
      ∀ lam ≥ 1, ∀ r ∈ (ppsSeprfReplayStart P sC G payload A lam).support,
        1 ≤ BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 []) → ∀ key : Str,
        ((D.activate lam r.1 key).map fun out => out.2.headD false) =
          (AvgPHETH.uniformDist (D.p.eval lam)).map fun w => second (encNat lam,r.1,key,w) := by
  obtain ⟨firstBudget,hB⟩ := seprfStartStep_budget A widthCode hMachine payload
  let clock := firstBudget+budget
  let f := seprfStartStep A widthCode payload
  let D := TwoStageNative.adversary clock f second
  have hClock (lam : ℕ) : firstBudget.eval lam ≤ clock.eval lam ∧ budget.eval lam ≤ clock.eval lam := by
    simp only [clock,Polynomial.eval_add]
    omega
  refine ⟨D,TwoStageNative.valid clock f second (seprfStartStep_poly A hA widthCode hMachinePoly payload) hSecond,
    fun lam => (hClock lam).2,?_,?_⟩
  · intro lam hLam
    rw [TwoStageNative.activate_first clock f second lam (fun tape _ => ⟨
      ((hB lam).2.2 tape).1.trans (hClock lam).1,((hB lam).2.2 tape).2.trans (hClock lam).1⟩)]
    exact seprfStartStep_law P sC G A widthCode payload lam (clock.eval lam)
      ((hB lam).1.trans (hClock lam).1) (hWidthCode lam hLam)
  · intro lam _ r hr hR key
    exact TwoStageNative.activate_second clock f second lam r.1 key
      (seprfReplayStart_nonempty P sC G payload A lam r hr hR) ((hB lam).2.1.trans (hClock lam).1)

end PPSLattice

end FILE_SEPRFNativeAdapter

section FILE_SEPRFActualApprox

open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace PPSLattice.FiniteCoins

private theorem replayApprox_one {α : Type} (p q : PMF α) : EventApprox p q 1 := by
  intro S
  have h (a : PMF α) : a.toOuterMeasure S ≤ 1 := by
    have hU : a.toOuterMeasure Set.univ = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
    rw [← hU]
    exact a.toOuterMeasure.mono (Set.subset_univ _)
  exact ⟨(h p).trans le_add_self,(h q).trans le_add_self⟩

private theorem replay_eventualGuard (P : Params) (c : ℕ) (hP : P.Valid c) :
    ∃ T ≥ 2, ∀ lam ≥ T, ∀ N ≥ 1, 4*P.B lam N+3 < P.q lam N := by
  obtain ⟨T,hT⟩ := hP.2.2.2.2 0
  refine ⟨max 2 T,le_max_left _ _,?_⟩
  intro lam hLam N hN
  have h2 : 2 ≤ lam := (le_max_left _ _).trans hLam
  have hT' : T ≤ lam := (le_max_right _ _).trans hLam
  have h := hT lam hT' N hN
  simp only [pow_zero,one_mul] at h
  have hNat : lam*(4*P.B lam N+2) ≤ P.q lam N := by exact_mod_cast h
  have hb := (Nat.mul_le_mul_right (4*P.B lam N+2) h2).trans hNat
  omega

/-- Guarded finite coins approximate the whole supported SEPRF replay with
one negligible error bound across both fixed challenge choices. -/
theorem finiteSeprf_supported_approx (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary) :
    ∃ ε : ℕ → ℝ, NoisyOWMPC.Negligible ε ∧
      ∀ lam ≥ 1, ∀ r ∈ (A.activate lam [] (BeyondDS.tup [])).support,
      ∀ payload secret : Bool, validReplay lam payload r.2 →
      ∀ nonce key : Str,
      let fields := BeyondDS.untup r.2
      let N := decBin (fields.getD 0 [])
      let i := decBin (fields.getD 1 [])
      let msg := fields.getD 2 []
      let s := sC lam N (P.n lam N) (P.q lam N)
      let ell := c46InLen P lam N
      let L := c46L P sC G lam N
      EventApprox (ppsSeprfFinishWith (totalFiniteConstruction46 P K sC H F G) F G s ell L
        payload secret A lam N i r.1 key nonce msg)
        (ppsSeprfFinishWith (construction46 P K sC H F G) F G s ell L
          payload secret A lam N i r.1 key nonce msg) (ENNReal.ofReal (ε lam)) := by
  obtain ⟨p,hCap⟩ := pps_field_and_dimension_polynomial P c hP A
  obtain ⟨T,_,hGuard⟩ := replay_eventualGuard P c hP
  let e := p*p+11*p
  let err := (A.p+2)*e
  let eps (lam : ℕ) : ℝ := if lam < T then 1 else ((err.eval lam : ℕ) : ℝ)*((2:ℝ)^lam)⁻¹
  have heps : NoisyOWMPC.Negligible eps := by
    have h := polynomial_times_inverse_pow_two_negligible err
    refine ⟨fun lam => by unfold eps; split <;> positivity,?_⟩
    intro k hk
    obtain ⟨L,hL⟩ := h.2 k hk
    refine ⟨max L T,fun lam hLam => ?_⟩
    simpa only [eps,if_neg (not_lt.mpr ((le_max_right _ _).trans hLam))] using
      hL lam ((le_max_left _ _).trans hLam)
  refine ⟨eps,heps,?_⟩
  intro lam hLam r hr payload secret hv nonce key
  dsimp only
  by_cases hT : lam < T
  · simpa only [eps,if_pos hT,ENNReal.ofReal_one] using replayApprox_one _ _
  let N := decBin ((BeyondDS.untup r.2).getD 0 [])
  let i := decBin ((BeyondDS.untup r.2).getD 1 [])
  let msg := (BeyondDS.untup r.2).getD 2 []
  have hv' : i ∈ Finset.Icc 1 N ∧ (payload = true → msg.length = lam) := hv
  have hN := (Finset.mem_Icc.mp hv'.1).1.trans (Finset.mem_Icc.mp hv'.1).2
  have hN0 : N ≠ 0 := by omega
  let I := construction46 P K sC H F G
  let E := totalFiniteConstruction46 P K sC H F G
  let u := P.n lam N
  let d := Nat.clog 2 N*P.m lam N
  let η : ℝ≥0∞ := ((e.eval lam : ℕ) : ℝ≥0∞)*coinError lam
  obtain ⟨hFields,hn,_⟩ := hCap lam r hr hN
  change u ≤ p.eval lam at hn
  change d+u*lam+lam ≤ p.eval lam at hFields
  have hd : d ≤ p.eval lam := by omega
  have heq : ENNReal.ofReal (eps lam) = ((A.p.eval lam+2 : ℕ) : ℝ≥0∞)*η := by
    have hCoin : ENNReal.ofReal (((2 : ℝ)^lam)⁻¹) = coinError lam := by rw [coinError,one_div]
    rw [show eps lam = ((err.eval lam : ℕ) : ℝ)*((2:ℝ)^lam)⁻¹ by simp [eps,hT],ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_natCast,hCoin]
    simp only [η,err,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Nat.cast_mul,mul_assoc]
  rw [heq]
  apply EventApprox.symm
  apply ppsSeprfFinishWith_eventApprox I E F G _ _ _ payload secret A lam N i r.1 key nonce msg η hv'.1 hv'.2
  · apply EventApprox.symm
    apply EventApprox.weaken_here (finiteCRS_eventApprox P c hP K sC H F G lam N hN)
    have h : u*d ≤ e.eval lam := by
      have h' := Nat.mul_le_mul hn hd
      simp [e]
      omega
    exact mul_le_mul' (by exact_mod_cast h) le_rfl
  · intro crs hc gk j mu _ _
    have hCI : crs ∈ (I.gsetup lam N).support := hc
    simp only [I,construction46,PMF.mem_support_map_iff] at hCI
    obtain ⟨mat,_,rfl⟩ := hCI
    apply EventApprox.symm
    have hRaw := construction46FiniteSkEnc_eventApprox P c hP K sC H F G lam N hN
      (hGuard lam (Nat.le_of_not_gt hT) N hN) mat (BeyondDS.tup [key,gk]) j mu
    have hBound : u+10*d+2*u*lam+3*lam ≤ e.eval lam := by
      rw [Nat.mul_assoc]
      simp [e]
      omega
    exact EventApprox.weaken_here hRaw (mul_le_mul' (by exact_mod_cast hBound) le_rfl)
  · intro crs _ gk S _ _
    have he : E.kgen lam N crs (BeyondDS.tup [key,gk]) S =
        I.kgen lam N crs (BeyondDS.tup [key,gk]) S := by
      simp [E,I,totalFiniteConstruction46,construction46FiniteKGen,hN0]
    rw [he]
    exact EventApprox.refl _ _

end PPSLattice.FiniteCoins

end FILE_SEPRFActualApprox

section FILE_SEPRFNativeFinishSecurity

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace PPSLattice

open ReactiveTape FiniteCoins

private theorem finishEncBin_cap (w : Str) : (encBin (decBin w)).length ≤ w.length := by
  rw [decBin_eq_wordValue]
  exact Word.bits_value_length _

private theorem decodeOriginalMove (lam : ℕ) (st move nonce key : Str) :
    decodeSeprfFields (encNat lam,BeyondDS.tup [st,move,nonce],key) =
      ((encNat lam).drop 1,st,decBin ((BeyondDS.untup move).getD 0 []),
        decBin ((BeyondDS.untup move).getD 1 []),(BeyondDS.untup move).getD 2 [],nonce,key) := by
  unfold decodeSeprfFields
  simp [bootField]

/-- A uniform native SEPRF adversary replays both key-substitution endpoints.
The challenge law is exact and the finite-coin loss is negligible. -/
private theorem proveSEPRFEndpointNegligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hC : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (hFE : F.Efficient) (hF : F.IsSEPRF)
    (G : Garb) (hGE : G.Efficient) (hG : G.IsBlindGarb)
    (payload secret : Bool) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsKeyChallengeGame P K sC H F G payload secret A lam (equivocatedKeyLaw F lam)) true).toReal -
        ((ppsKeyChallengeGame P K sC H F G payload secret A lam (fun width _ => F.setup lam width)) true).toReal| := by
  let E := totalFiniteConstruction46 P K sC H F G
  have hEE := totalFiniteConstruction46_efficient P c hP K sC hC H hH F hFE G hGE hG
  obtain ⟨dim,hDim,hDimLaw⟩ := construction46_dimension_codes_poly P c hP K sC hC
  obtain ⟨width,hWidth,hWidthLaw⟩ := construction46_garbled_length_poly P c hP K sC hC G hGE hG
  obtain ⟨setup,pSetup,hSetup,hSetupLaw⟩ := hEE.1
  obtain ⟨gab,pGab,hGab,hGabLaw⟩ := hGE.1
  obtain ⟨enc,pEnc,hEnc,hEncLaw⟩ := hEE.2.2.2.2.1
  obtain ⟨gen,pGen,hGen,hGenLaw⟩ := hEE.2.2.2.1
  obtain ⟨eval,hEval,hEvalLaw⟩ := hFE.2.1
  let conv := @PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable
  let M : SeprfBootPrograms := ⟨dim,width,setup,pSetup,gab,pGab,enc,pEnc,eval⟩
  have he : Poly M.encrypt := conv hEnc
  have hWidthExact (lam : ℕ) (hl : 1 ≤ lam) (N : ℕ) (hn : 1 ≤ N) :=
    hWidthLaw ⟨lam,N,hl,hn⟩
  obtain ⟨pDim,pWidth,pKey,pCrs,pGarb,hPublic⟩ :=
    seprfPublic_bounds A M E F G hEE hFE hGE (conv hDim) (conv hWidth)
  obtain ⟨B,hB⟩ := seprfFinish_budget A M pGen pDim pWidth pKey pCrs pGarb he payload
  let aux := replayAuxBudget A pEnc pGen
  let cap := replayFrameBudget A he pEnc
  let second := finiteSeprfFinish A M gen pGen aux cap B payload secret
  have hBootPoly := bootSeprf_poly M payload secret (conv hDim) (conv hWidth) (conv hSetup)
    (conv hGab) he (conv hEval)
  have hSecond : Poly second := finiteSeprfFinish_poly A (conv hA) M gen (conv hGen) pGen aux cap B payload secret
    hBootPoly he
  obtain ⟨D,hD,hDB,hFirst,hFinish⟩ := pps_seprf_native_adversary P sC G payload A (conv hA)
    width hWidth (conv hWidth) hWidthExact second hSecond (5*B)
  obtain ⟨eps,heps,hApprox⟩ := finiteSeprf_supported_approx P c hP K sC H F G A
  apply pps_seprf_transition_of_native_replay P K sC H F hF G payload secret A D hD eps heps
    (fun lam hl N hN => construction46_garbled_width_pos P c hP K sC hC G hG lam N hl hN) hFirst
  intro lam hl branch r hr _ _ _ hWL _ key hK
  change 1 ≤ BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 []) at hWL
  change key ∈ (replayKeys F lam branch (BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 []))
    ((BeyondDS.untup r.2).getD 1 [])).support at hK
  obtain ⟨st,move,nonce,hState,hPublicWire,_,hMove,hNL,hValid,hOriginal⟩ :=
    replayStart_fields_supported P sC G payload A lam r hr hWL
  let fields := BeyondDS.untup move
  let N := decBin (fields.getD 0 [])
  let i := decBin (fields.getD 1 [])
  let msg := fields.getD 2 []
  let s := sC lam N (P.n lam N) (P.q lam N)
  let ell := c46InLen P lam N
  let out := c46OutLen P lam N
  let L := c46L P sC G lam N
  have hValid' : i ∈ Finset.Icc 1 N ∧ (payload = true → msg.length = lam) := hValid
  have hN := (Finset.mem_Icc.mp hValid'.1).1.trans (Finset.mem_Icc.mp hValid'.1).2
  have hNCap : (encBin N).length ≤ A.p.eval lam :=
    (finishEncBin_cap (fields.getD 0 [])).trans ((BeyondDS.untup_field_length_le move 0).trans hMove)
  have hMsg : msg.length ≤ A.p.eval lam :=
    (BeyondDS.untup_field_length_le move 2).trans hMove
  have hDimEq := hDimLaw ⟨lam,N,hl,hN⟩
  have hWidthEq := hWidthExact lam hl N hN
  obtain ⟨hs,hell,hL,hCrs,hGarb,hKey⟩ := hPublic lam N s ell out L hNCap hDimEq hWidthEq
  have hk : key ∈ (replayKeys F lam branch L nonce).support := by
    rw [hPublicWire] at hK
    simpa only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
      BeyondDS.decNat_encNat_checked] using hK
  have hKeyCap := hKey nonce hNL branch key hk
  have hBudget := hB lam N i s ell L hNCap (Finset.mem_Icc.mp hValid'.1).2 hs hell hL
  have hZero := hBudget [] [] [] nonce [] [] [] (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    hNL.le (Nat.zero_le _)
  have hClock : ((encNat lam).drop 1).length = lam := by simp [encNat]
  have hAvail : 5*B.eval lam ≤ D.p.eval lam := by simpa using hDB lam
  rw [hFinish lam hl r hr hWL key]
  rw [show second = finiteSeprfFinish A M gen pGen aux cap B payload secret by rfl,
    finiteSeprfFinish_tape A M gen pGen aux cap B payload secret lam (D.p.eval lam) r.1 key hAvail]
  rw [hState]
  have hWire := decodeOriginalMove lam st move nonce key
  rw [finiteSeprfFinish_law A M E F G gen pGen B he payload secret lam N i s ell L _ st nonce msg key hWire]
  · have hap := hApprox lam hl (st,move) hOriginal payload secret hValid nonce key
    have hi := ppsSeprfFinishWith_eq_ideal P c hP K sC hC H F hF G hG payload secret branch A lam N i
      st key nonce msg move hl hValid'.1 hNL hValid'.2 hk rfl rfl rfl
    rw [← hi]
    exact hap
  · intro k
    have hWidthDrop : ((M.width (BeyondDS.tup [encNat lam,encBin N])).drop 1).length = L := by
      change ((width (BeyondDS.tup [encNat lam,encBin N])).drop 1).length = L
      rw [show width (BeyondDS.tup [encNat lam,encBin N]) = encNat L from hWidthEq]
      simp [encNat]
    simpa only [hClock] using bootSeprf_law M E F G payload secret ((encNat lam).drop 1) st
      N i s ell out L msg nonce key (B.eval lam)
      (by simpa only [hClock,M,C46Input.code,s,ell,out] using hDimEq) (by simpa only [hClock] using hWidthDrop)
      (fun k t => hEvalLaw (k,t))
      (by rw [hClock]; simpa only [AvgPHETH.uniformDist,PMF.map_comp,Function.comp_def,M,E] using hSetupLaw (lam,N))
      (by rw [hClock]; simpa only [AvgPHETH.uniformDist,PMF.map_comp,Function.comp_def,M] using hGabLaw (lam,s,ell))
      (fun crs msk m => by
        rw [hClock]
        simpa only [AvgPHETH.uniformDist,PMF.map_comp,Function.comp_def,M,E] using hEncLaw (lam,N,crs,msk,i,m))
      (by simpa only [hClock] using hZero.1) (by simpa only [hClock] using hZero.2.1)
      (fun crs hcrs gk hgk m hm => by
        have hm' : m.length ≤ lam+A.p.eval lam := by
          rw [hClock] at hm
          omega
        have hh := hBudget crs gk key nonce m st [] (hCrs crs (by simpa only [hClock] using hcrs))
          (hGarb gk (by simpa only [hClock] using hgk)) hKeyCap hNL.le hm'
        simpa only [hClock] using hh.2.2.1)
      (by simpa only [hClock] using hZero.2.2.2.1) hZero.2.2.2.2.1 k
  · intro lam N crs msk i mu
    simpa only [AvgPHETH.uniformDist,PMF.map_comp,Function.comp_def,M,E] using hEncLaw (lam,N,crs,msk,i,mu)
  · intro lam N crs msk S
    simpa only [AvgPHETH.uniformDist,PMF.map_comp,Function.comp_def,E] using hGenLaw (lam,N,crs,msk,S)
  · intro crs hcrs gk hgk T
    exact (hBudget crs gk key nonce [] st T (hCrs crs hcrs) (hGarb gk hgk) hKeyCap hNL.le
      (Nat.zero_le _)).2.2.2.2.2

end PPSLattice

end FILE_SEPRFNativeFinishSecurity

open QAlgorithms.Complexity PPSLattice

theorem solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hC : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (hFE : F.Efficient) (hF : F.IsSEPRF)
    (G : Garb) (hGE : G.Efficient) (hG : G.IsBlindGarb)
    (payload secret : Bool) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsKeyChallengeGame P K sC H F G payload secret A lam (equivocatedKeyLaw F lam)) true).toReal -
        ((ppsKeyChallengeGame P K sC H F G payload secret A lam (fun width _ => F.setup lam width)) true).toReal| := by
  exact proveSEPRFEndpointNegligible P c hP K sC hC H hH F hFE hF G hGE hG payload secret A hA
