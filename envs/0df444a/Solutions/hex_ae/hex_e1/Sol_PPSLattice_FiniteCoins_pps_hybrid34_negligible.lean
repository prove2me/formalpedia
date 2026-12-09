-- Prove2me | solution 1 for PPSLattice.FiniteCoins.pps_hybrid34_negligible
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:49:35.996057+00:00
-- url     : https://prove2.me/submissions/f99aacec-d276-45a2-8a6d-fd446f0cb62a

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
import Definitions.hex_69.hex_9a.Def_PPSLattice_garbRun
import Definitions.hex_dd.hex_4f.Def_PPSLattice_decSet
import Definitions.hex_91.hex_2f.Def_RestrictedDec_Adversary
import Theorems.hex_65.hex_fb.Thm_PPSLattice_FiniteCoins_ppsChallengeInput_polyTimeOn
import Theorems.hex_70.hex_3f.Thm_PPSLattice_FiniteCoins_finiteChallengeCircuits_eventApprox
import Theorems.hex_c3.hex_79.Thm_PPSLattice_FiniteCoins_pptSampler_finiteFigureCode
open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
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

namespace PPSLattice

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt_construction (w n : ℕ) (hn : n < 2^w) :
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
  rw [decBin_fixedBits_of_lt_construction _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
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
namespace PPSLattice

theorem integerExpNegative_zero (L r : ℕ) :
    integerExpNegative 0 L r = 2^r := by
  have hTaylor : rationalTaylor 0 (r+L+2) = 1 := by
    unfold rationalTaylor
    rw [Finset.sum_eq_single (0 : ℕ)]
    · norm_num
    · intro b _ hb
      simp [zero_pow hb]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr (by omega)))
  have hRat : rationalExpNegative 0 L r = 1 := by
    simp [rationalExpNegative, hTaylor, ratClamp]
  simp [integerExpNegative, floorMagnitude, hRat, ← Nat.cast_pow]

theorem weightedChoice_lt_length (ws : List ℕ) (r : ℕ) (hr : r < ws.sum) :
    weightedChoice ws r < ws.length := by
  induction ws generalizing r with
  | nil => simp at hr
  | cons w ws ih =>
    rw [List.sum_cons] at hr
    by_cases h : r < w
    · simp [weightedChoice,h]
    · have h' := ih (r-w) (by omega)
      simp only [weightedChoice, h, if_false, List.length_cons]
      omega

private theorem gaussianWeights_len (σ T r : ℕ) : (gaussianWeights σ T r).length = 2*T+1 := by
  simp [gaussianWeights]

private theorem gaussianWeights_mid (σ T r : ℕ) :
    (gaussianWeights σ T r)[T]'(by rw [gaussianWeights_len]; omega) = 2^r := by
  simp [gaussianWeights, gaussianMagnitude, integerExpNegative_zero]

private theorem gaussianWeights_sum_ge (σ T r : ℕ) : 2^r ≤ (gaussianWeights σ T r).sum := by
  let ws := gaussianWeights σ T r
  have hws := gaussianWeights_len σ T r
  let i : Fin ws.length := ⟨T, by change T < (gaussianWeights σ T r).length; rw [hws]; omega⟩
  have hi : ws[i.val] = 2^r := gaussianWeights_mid σ T r
  change 2^r ≤ ws.sum
  rw [← hi]
  have hf := List.sum_ofFn (f := fun j : Fin ws.length => ws[j.val])
  rw [List.ofFn_getElem] at hf
  rw [hf]
  exact Finset.single_le_sum (f := fun j : Fin ws.length => ws[j.val])
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem gaussianIndex_range (σ T r : ℕ) :
    Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) =
      {z | z.natAbs ≤ T} := by
  have hf := gaussianWeights_len σ T r
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < 2*T+1 := i.isLt.trans_eq hf
    change ((i.val : ℤ)-T).natAbs ≤ T
    have h : |(i.val : ℤ)-T| ≤ (T : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast (show ((((i.val : ℤ)-T).natAbs : ℕ) : ℤ) ≤ (T : ℤ) by
      rw [Int.natCast_natAbs]; exact h)
  · intro hz
    have hz' : |z| ≤ (T : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hz
    obtain ⟨hlo,hhi⟩ := abs_le.mp hz'
    have hi : (z+T).toNat < (gaussianWeights σ T r).length := by rw [hf]; omega
    refine ⟨⟨(z+T).toNat, hi⟩, ?_⟩
    change ((z+T).toNat : ℤ)-(T : ℤ) = z
    omega

theorem scalarGaussianOffset_short (σ T r ticket : ℕ) :
    ((scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ)).natAbs ≤ T := by
  have hp : 0 < (gaussianWeights σ T r).sum :=
    (by positivity : 0 < (2 : ℕ)^r).trans_le (gaussianWeights_sum_ge σ T r)
  have hlt : scalarGaussianOffset σ T r ticket < (gaussianWeights σ T r).length :=
    weightedChoice_lt_length _ _ (Nat.mod_lt _ hp)
  have hh : (scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ) ∈
      Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) :=
    ⟨⟨_, hlt⟩,rfl⟩
  rwa [gaussianIndex_range] at hh

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary
namespace PPSLattice.FiniteCoins

theorem finiteSmudging_abs_le {m chi lam : ℕ} {z : ℤ} (h : z ∈ (finiteSmudging m chi lam).support) :
    |z| ≤ (smudgeRadius m chi : ℤ) :=
  (finiteSmudging_properties.2 m chi lam).2.1 z h

theorem finiteGaussian_abs_le {σ T r b : ℕ} {z : ℤ} (h : z ∈ (finiteGaussian σ T r b).support) :
    |z| ≤ (T : ℤ) := by
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast scalarGaussianOffset_short σ T r (Word.value w)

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

theorem hardwireRandomWords_support {pS pE pP pEt pT pR : PMF Str} {w : Str}
    (h : w ∈ (hardwireRandomWords pS pE pP pEt pT pR).support) :
    ∃ s ∈ pS.support, ∃ e ∈ pE.support, ∃ P ∈ pP.support, ∃ et ∈ pEt.support,
      ∃ tg ∈ pT.support, ∃ r ∈ pR.support,
        w = BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [s,e],BeyondDS.tup [P,et]],BeyondDS.tup [tg,r]] := by
  simp only [hardwireRandomWords,pairLaw,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
  obtain ⟨left,⟨se,⟨s,hs,e,he,rfl⟩,pe,⟨P,hP,et,hEt,rfl⟩,rfl⟩,tr,⟨tg,hT,r,hR,rfl⟩,rfl⟩ := h
  exact ⟨s,hs,e,he,P,hP,et,hEt,tg,hT,r,hR,rfl⟩

theorem construction46FiniteGSetup_positive_law (P : Params) (lam N : ℕ) (hN : 1 ≤ N) :
    construction46FiniteGSetup P lam N =
      (finiteMatrix (P.q lam N) lam (P.n lam N) (Nat.clog 2 N*P.m lam N)).map (encMat (P.q lam N)) := by
  unfold construction46FiniteGSetup
  rw [if_neg (by omega : N ≠ 0)]

theorem iidVec_component_support {α : Type} (p : PMF α) (n : ℕ) {v : Fin n → α}
    (hv : v ∈ (iidVec p n).support) (i : Fin n) : v i ∈ p.support := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hv
    obtain ⟨a,ha,b,hb,rfl⟩ := hv
    exact Fin.cases ha (fun i => ih hb i) i

/-- Interpret every actual supported hardwired word as the six intended native fields,
including deterministic bound witnesses for the two signed noise vectors. -/
theorem preparedHardwireLaw_support (prep : SkEncInput → PreparedSkEnc) (a : SkEncInput) (w : Str)
    (hQ : 0 < (prep a).q) (hR : 0 < (prep a).paddingRange)
    (h : w ∈ (preparedHardwireLaw prep a).support) :
    let p := prep a
    ∃ (s : Fin p.n → ZMod p.q) (e : Fin p.width → ℤ)
      (Pm : Matrix (Fin p.n) (Fin p.lam) (ZMod p.q)) (et : Fin p.lam → ℤ)
      (tg : Fin p.lam → ZMod p.q) (r : Fin (p.width+p.n*p.lam+p.lam) → ℕ),
      (∀ i, |e i| ≤ (p.cutoff : ℤ)) ∧
      (∀ j, |et j| ≤ (smudgeRadius p.m p.chit : ℤ)) ∧
      (∀ j, tg j ∈ (finiteGuardTag p.q p.B p.lam).support) ∧
      (∀ j, r j < p.paddingRange) ∧
      w = assembleHardwiredWords (skEncInputCode a) (BeyondDS.tup [encNat p.n,encBin p.q])
        (BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [encVec p.q s,encVec p.q (fun i => (e i : ZMod p.q))],
          BeyondDS.tup [encMat p.q Pm,encVec p.q (fun i => (et i : ZMod p.q))]],
          BeyondDS.tup [encVec p.q tg,BeyondDS.tup ((List.ofFn r).map encBin)]]) := by
  let p := prep a
  let : NeZero p.q := ⟨Nat.ne_of_gt hQ⟩
  obtain ⟨words,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨s,hs,e,he,Pm,hPm,et,het,tg,htg,r,hr,rfl⟩ := hardwireRandomWords_support hw
  obtain ⟨sv,hsv,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  obtain ⟨ev,hev,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
  obtain ⟨PmV,hPmV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hPm
  obtain ⟨etV,hetV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 het
  obtain ⟨tgV,htgV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 htg
  obtain ⟨rV,hrV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  let r (j : Fin (p.width+p.n*p.lam+p.lam)) := decBin (rV j)
  have hrElem (j : Fin (p.width+p.n*p.lam+p.lam)) : r j < p.paddingRange ∧ encBin (r j) = rV j := by
    have hj := iidVec_component_support _ _ hrV j
    obtain ⟨coins,_,h⟩ := (PMF.mem_support_map_iff _ _ _).1 hj
    change encBin (decBin coins % p.paddingRange) = rV j at h
    have hv : r j = decBin coins % p.paddingRange := by simp [r,← h]
    exact ⟨hv ▸ Nat.mod_lt _ hR,by rwa [hv]⟩
  refine ⟨fun j => (sv j : ZMod p.q),ev,PmV,etV,fun j => (tgV j : ZMod p.q),r,
    ?_,?_,?_,fun j => (hrElem j).1,?_⟩
  · intro j
    exact finiteGaussian_abs_le (iidVec_component_support _ _ hev j)
  · intro j
    exact finiteSmudging_abs_le (iidVec_component_support _ _ hetV j)
  · intro j
    have h := iidVec_component_support _ _ htgV j
    obtain ⟨t,ht,h⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    change (t.val : ℤ) = tgV j at h
    change (tgV j : ZMod p.q) ∈ (finiteGuardTag p.q p.B p.lam).support
    dsimp only [TagInput] at t ht h
    have he : (tgV j : ZMod p.q) = t := by
      calc
        _ = ((t.val : ℤ) : ZMod p.q) := congrArg (fun z : ℤ => (z : ZMod p.q)) h.symm
        _ = _ := (Int.cast_natCast t.val).trans (ZMod.natCast_zmod_val t)
    rw [he]
    exact ht
  have hrEq : (List.ofFn r).map encBin = List.ofFn rV := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact (hrElem j).2
  rw [hrEq]
  rfl


end PPSLattice.FiniteCoins

namespace PPSLattice

theorem PolyTimeOn.garbReplayEncodedOutputLength {ι : Type} {code out : ι → Str}
    (h : PolyTimeOn code out) : ∃ p : Polynomial ℕ, ∀ a, (out a).length ≤ p.eval (code a).length := by
  obtain ⟨f, ⟨M⟩, hf⟩ := h
  obtain ⟨p, hp⟩ := Turing.TM2ComputableInPolyTime.finiteScheme_encodedOutputLength_le_polynomial M
  exact ⟨p, fun a => hf a ▸ hp (code a)⟩

end PPSLattice


open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice

/-- Turn the adversary's guess into a success bit for a fixed hidden bit. -/
def scoreGuess (bit : Bool) (guess : Bool) : Bool := decide (guess = bit)

/-- A random guess scores a random success bit for either challenge value. -/
theorem uniform_scoreGuess (bit : Bool) :
    (PMF.uniformOfFintype Bool).map (scoreGuess bit) = PMF.uniformOfFintype Bool := by
  apply PMF.ext
  intro b
  cases bit <;> cases b <;>
    simp [PMF.map_apply, tsum_fintype, scoreGuess]

private theorem bool_masses (p : PMF Bool) : p false + p true = 1 := by
  simpa [tsum_fintype, Fintype.sum_bool, add_comm] using p.tsum_coe

private theorem bool_masses_real (p : PMF Bool) : (p false).toReal + (p true).toReal = 1 := by
  rw [← ENNReal.toReal_add (p.apply_ne_top false) (p.apply_ne_top true), bool_masses]
  simp

/-- A uniform binary challenge has success advantage exactly half the difference in
acceptance probabilities of its two fixed-challenge experiments. -/
theorem guessAdvantage_eq_half (guesses : Bool → PMF Bool) :
    |(((PMF.uniformOfFintype Bool).bind (fun bit => (guesses bit).map (scoreGuess bit))) true).toReal -
        1 / 2| =
      |((guesses true) true).toReal - ((guesses false) true).toReal| / 2 := by
  have hfalse : ((guesses false).map (scoreGuess false)) true = guesses false false := by
    simp [PMF.map_apply, tsum_fintype, scoreGuess]
  have htrue : ((guesses true).map (scoreGuess true)) true = guesses true true := by
    simp [PMF.map_apply, tsum_fintype, scoreGuess]
  have hmix :
      ((PMF.uniformOfFintype Bool).bind (fun bit => (guesses bit).map (scoreGuess bit))) true =
        (2:ℝ≥0∞)⁻¹ * guesses false false + (2:ℝ≥0∞)⁻¹ * guesses true true := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, hfalse, htrue]
    simp [add_comm]
  rw [hmix, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul]
  · have hmass := bool_masses_real (guesses false)
    have htwo : ((2:ℝ≥0∞)⁻¹).toReal = 1/2 := by norm_num
    rw [htwo, show 1 / 2 * (guesses false false).toReal +
        1 / 2 * (guesses true true).toReal - 1 / 2 =
        ((guesses true true).toReal - (guesses false true).toReal) / 2 by linarith]
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  · exact ENNReal.mul_ne_top (by norm_num) ((guesses false).apply_ne_top false)
  · exact ENNReal.mul_ne_top (by norm_num) ((guesses true).apply_ne_top true)

end PPSLattice

namespace PPSLattice

theorem negligible_of_three_bounds {f e₁ e₂ e₃ : ℕ → ℝ}
    (hf : ∀ lam, 0 ≤ f lam)
    (h₁ : NoisyOWMPC.Negligible e₁) (h₂ : NoisyOWMPC.Negligible e₂) (h₃ : NoisyOWMPC.Negligible e₃)
    (h : ∀ lam ≥ 1, f lam ≤ e₁ lam + e₂ lam + e₃ lam) : NoisyOWMPC.Negligible f := by
  refine ⟨hf,?_⟩
  intro c hc
  obtain ⟨s₁,hs₁⟩ := h₁.2 (c+1) (by linarith)
  obtain ⟨s₂,hs₂⟩ := h₂.2 (c+1) (by linarith)
  obtain ⟨s₃,hs₃⟩ := h₃.2 (c+1) (by linarith)
  refine ⟨max 3 (max (max s₁ s₂) s₃),?_⟩
  intro lam hLam
  have hlam : 3 ≤ lam := (le_max_left _ _).trans hLam
  have hl : (3 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hlp : (0 : ℝ) < lam := by linarith
  have hts := (le_max_right 3 _).trans hLam
  have hts12 := (le_max_left (max s₁ s₂) s₃).trans hts
  have a := hs₁ lam ((le_max_left _ _).trans hts12)
  have b := hs₂ lam ((le_max_right _ _).trans hts12)
  have d := hs₃ lam ((le_max_right _ _).trans hts)
  calc
    f lam ≤ e₁ lam + e₂ lam + e₃ lam := h lam (by omega)
    _ ≤ 3 * (lam : ℝ)^(-(c+1)) := by linarith
    _ ≤ (lam : ℝ) * (lam : ℝ)^(-(c+1)) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = (lam : ℝ)^(-c) := by
      conv_lhs => lhs; rw [← Real.rpow_one (lam : ℝ)]
      rw [← Real.rpow_add hlp]
      congr 1
      ring

end PPSLattice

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

theorem garbFair_support_length {n : ℕ} {w : Str} (hw : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  unfold AvgPHETH.uniformDist at hw
  rw [PMF.support_map] at hw
  obtain ⟨f,_,h⟩ := hw
  rw [← h, List.length_ofFn]

end PPSLattice


open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace PPSLattice

/-- Retain the adversary's guess in one fixed branch of the published
blind-garbling experiment. -/
noncomputable def garbGuess (G : Garb) (D : RestrictedDec.Adversary) (lam : ℕ) (simulated : Bool) : PMF Bool :=
  (D.activate lam [] (BeyondDS.tup [])).bind fun r =>
    let fs := BeyondDS.untup r.2
    let s := BeyondDS.decNat (fs.getD 0 [])
    let ell := BeyondDS.decNat (fs.getD 1 [])
    if 1 ≤ s ∧ 1 ≤ ell then
      (G.setup lam s ell).bind fun gk =>
        garbRun G D lam s ell gk simulated (D.p.eval lam) 0 [] r.1 (encNat lam)
    else PMF.uniformOfFintype Bool

private theorem garbGame_guessMixture (G : Garb) (D : RestrictedDec.Adversary) (lam : ℕ) :
    garbGame G D lam = (PMF.uniformOfFintype Bool).bind fun b =>
      (garbGuess G D lam b).map (scoreGuess b) := by
  unfold garbGuess
  simp only [PMF.map_bind]
  rw [← PMF.bind_comm]
  unfold garbGame
  congr 1
  funext init
  dsimp only
  by_cases h : 1 ≤ BeyondDS.decNat ((BeyondDS.untup init.2).getD 0 []) ∧
      1 ≤ BeyondDS.decNat ((BeyondDS.untup init.2).getD 1 [])
  · simp only [if_pos h,PMF.map_bind]
    rfl
  · simp only [if_neg h,uniform_scoreGuess,PMF.bind_const]

/-- Security of the published garbling game bounds the full real versus
simulated acceptance gap for the same valid adversary. -/
theorem garb_fixed_guess_gap_negligible (G : Garb) (hG : G.IsBlindGarb)
    (D : RestrictedDec.Adversary) (hD : D.Valid) :
    NoisyOWMPC.Negligible fun lam =>
      |((garbGuess G D lam false) true).toReal - ((garbGuess G D lam true) true).toReal| := by
  refine ⟨fun _ => abs_nonneg _,?_⟩
  intro c hc
  obtain ⟨start,hStart⟩ := (hG.2.2.1 D hD).2 (c+1) (by linarith)
  refine ⟨max 2 start, fun lam hlam => ?_⟩
  have hLam : (2 : ℝ) ≤ lam := by exact_mod_cast (le_max_left _ _).trans hlam
  have hBound := hStart lam ((le_max_right _ _).trans hlam)
  change |((garbGame G D lam) true).toReal - 1/2| ≤ _ at hBound
  rw [garbGame_guessMixture,guessAdvantage_eq_half,abs_sub_comm] at hBound
  let gap := |((garbGuess G D lam false) true).toReal - ((garbGuess G D lam true) true).toReal|
  have h : gap / 2 ≤ (lam : ℝ)^(-(c+1)) := hBound
  change gap ≤ (lam : ℝ)^(-c)
  have hPos : (0 : ℝ) < lam := by linarith
  calc
    _ ≤ 2 * (lam : ℝ)^(-(c+1)) := by linarith
    _ ≤ (lam : ℝ) * (lam : ℝ)^(-(c+1)) := mul_le_mul_of_nonneg_right hLam (by positivity)
    _ = _ := by
      conv_lhs => lhs; rw [← Real.rpow_one (lam : ℝ)]
      rw [← Real.rpow_add hPos]
      congr 1
      ring

/-- Relate the exact PPS garbling challenge to a single uniform native
adversary whose endpoint acceptance errors have a shared negligible bound. -/
theorem pps_garb_transition_of_native_replay (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (payload : Bool) (A D : RestrictedDec.Adversary) (hD : D.Valid)
    (ε : ℕ → ℝ) (hε : NoisyOWMPC.Negligible ε)
    (hReplay : ∀ lam ≥ 1, ∀ b : Bool,
      |((ppsHybrid34 P K sC H F G payload b A lam) true).toReal - ((garbGuess G D lam b) true).toReal| ≤ ε lam) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsHybrid34 P K sC H F G payload false A lam) true).toReal -
        ((ppsHybrid34 P K sC H F G payload true A lam) true).toReal| := by
  apply negligible_of_three_bounds (fun _ => abs_nonneg _) hε (garb_fixed_guess_gap_negligible G hG D hD) hε
  intro lam hlam
  let q (b : Bool) := ((ppsHybrid34 P K sC H F G payload b A lam) true).toReal
  let t (b : Bool) := ((garbGuess G D lam b) true).toReal
  change |q false - q true| ≤ ε lam + |t false - t true| + ε lam
  have a : |q false - t false| ≤ ε lam := hReplay lam hlam false
  have b : |t true - q true| ≤ ε lam := (abs_sub_comm (q true) (t true)) ▸ hReplay lam hlam true
  linarith [abs_sub_le (q false) (t true) (q true),abs_sub_le (q false) (t false) (t true)]

end PPSLattice

namespace PPSLattice.FiniteCoins

theorem decBin_lt_pow (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have h : decBin (b :: w) = 2 * decBin w + b.toNat := by cases b <;> rfl
    cases b <;> simp only [h, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ'] <;> omega

end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins

theorem pptSampler_map {ι : Type} {code : ι → Str} {law : ι → PMF Str} (f : Str → Str)
    (hf : PolyTimeComputable f) (h : PPTSampler code law) : PPTSampler code (fun a => (law a).map f) := by
  obtain ⟨M, p, hM, hAgree⟩ := h
  refine ⟨fun w => f (M w), p, composeConstruction hf hM, ?_⟩
  intro a
  change (law a).map f = _
  rw [hAgree a, PMF.map_comp]
  rfl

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

namespace PPSLattice

theorem poly_binaryDigits : Poly (Nat.bits : ℕ → List Bool) :=
  ⟨PolyProgram.natAsList⟩

theorem poly_wordValue : Poly (Word.value : List Bool → ℕ) :=
  ⟨BooleanLists.valueProgram⟩

end PPSLattice


open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice.FiniteCoins

/-- The same finite Figure 1 draws as in the actual implementation, sampled before the garbling
algorithm sees the circuit. The master-key argument does not enter the hardwired figure. -/
noncomputable def finiteFixedChallengeCircuit (P : Params) (K : Str → RestrictedDec.Circuit)
    (a : SkEncInput) : PMF RestrictedDec.Circuit :=
  (preparedHardwireLaw (sourcePreparedSkEnc P) a).map K

theorem finiteFixedChallengeCircuit_ppt (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC) :
    PPTSampler skEncInputCode (fun a => (finiteFixedChallengeCircuit P K a).map RestrictedDec.Circuit.code) := by
  obtain ⟨compiler,hC,he⟩ := hK.1
  have hc : compiler = fun w => (K w).code := funext he
  rw [hc] at hC
  simpa only [finiteFixedChallengeCircuit,PMF.map_comp,Function.comp_def] using
    pptSampler_map (fun w => (K w).code) hC
      (pptSampler_finiteFigureCode P c hP)

theorem finiteFixedChallengeCircuit_size (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (lam N i : ℕ) (hi : i ∈ Finset.Icc 1 N) (mu msk : Str) (hmu : mu.length = lam)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N)))
    (C : RestrictedDec.Circuit)
    (hC : C ∈ (finiteFixedChallengeCircuit P K (lam,N,encMat (P.q lam N) A,msk,i,mu)).support) :
    circSize C ≤ sC lam N (P.n lam N) (P.q lam N) := by
  have hN : 1 ≤ N := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let d := Nat.clog 2 N*m
  let R := 2^(Nat.clog 2 q+lam)/q
  let a : SkEncInput := (lam,N,encMat q A,msk,i,mu)
  obtain ⟨hq,hn,_⟩ := hP.1 lam N hN
  have hR : 0 < R := Nat.div_pos
    ((Nat.le_pow_clog (by decide : 1 < 2) q).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _))) hq.pos
  obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hC
  have hs := preparedHardwireLaw_support (sourcePreparedSkEnc P) a w (by exact hq.pos) (by exact hR) hw
  let p : PreparedSkEnc := ⟨lam,q,n,m,d,P.chi lam N,P.chit lam N,P.B lam N,2*(P.chi lam N)^2+lam,
    4*(lam+(2*(P.chi lam N)^2+lam)+1),2*(4*(lam+(2*(P.chi lam N)^2+lam)+1))+lam,R⟩
  have hPrep : sourcePreparedSkEnc P a = p := by
    simp only [sourcePreparedSkEnc,a,if_neg (by omega : N ≠ 0)]
    rfl
  rw [hPrep] at hs
  obtain ⟨s,e,Pm,et,tg,r,_,_,_,hr,hw⟩ := hs
  have hBits : ∀ t ∈ List.ofFn r, t < R := by
    intro t ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact hr j
  have hw' := hw.trans (assembleHardwiredWords_eq_figCode lam N n q m A i mu msk s
    (fun j => (e j : ZMod q)) Pm (fun j => (et j : ZMod q)) tg (List.ofFn r))
  rw [hw']
  exact (hK.2.2 lam N n q hq A s _ Pm _ tg i mu _ hi hmu List.length_ofFn hBits).1

/-- The finite challenge family includes any secret message law, so a fixed or independently
sampled payload can use the same statistical circuit bound. -/
noncomputable def finiteChallengeCircuits (P : Params) (K : Str → RestrictedDec.Circuit)
    (lam N i : ℕ) (crs : Str) (muLaw : PMF Str) : PMF RestrictedDec.Circuit :=
  muLaw.bind fun mu => finiteFixedChallengeCircuit P K (lam,N,crs,[],i,mu)

/-- Cooking a native garbling request from a checked code cannot alter its circuit. -/
theorem garb_decCircuit_code (C : RestrictedDec.Circuit) : RestrictedDec.decCircuit C.code = some C := by
  unfold RestrictedDec.decCircuit
  simp only [RestrictedDec.Circuit.code,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
    List.map_map,Function.comp_def,BeyondDS.decNat_encNat_checked]
  cases C
  simp

theorem hardwire_independent_master (P : Params) (lam N : ℕ) (crs msk : Str) (i : ℕ) (mu : Str) :
    preparedHardwireLaw (sourcePreparedSkEnc P) (lam,N,crs,msk,i,mu) =
      preparedHardwireLaw (sourcePreparedSkEnc P) (lam,N,crs,[],i,mu) := by
  unfold preparedHardwireLaw
  dsimp only
  congr 1
  funext w
  simp [assembleHardwiredWords,skEncInputCode,sourcePreparedSkEnc]

/-- Nonces can be chosen before the circuit-oracle answer, with exactly the same full
finite ciphertext law. A nonce abort can therefore be decided before asking the oracle. -/
theorem finiteOrdinaryCipher_law (P : Params) (K : Str → RestrictedDec.Circuit) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs eqKey gk : Str) (i : ℕ) (mu : Str) :
    construction46FiniteSkEnc P K F G (lam,N,crs,BeyondDS.tup [eqKey,gk],i,mu) =
      (AvgPHETH.uniformDist lam).bind fun nonce =>
        (finiteFixedChallengeCircuit P K (lam,N,crs,[],i,mu)).bind fun C =>
          (G.circGarb gk C).map fun garbled => BeyondDS.tup [nonce,xorStr (F.eval eqKey nonce) garbled] := by
  simp only [construction46FiniteSkEnc,construction46SkEncFromHardwire,BeyondDS.untup_tup_checked,
    List.getD_cons_zero,List.getD_cons_succ,hardwire_independent_master,finiteFixedChallengeCircuit,
    PMF.bind_map,Function.comp_def]
  rw [PMF.bind_comm (AvgPHETH.uniformDist lam)
    (preparedHardwireLaw (sourcePreparedSkEnc P) (lam,N,crs,[],i,mu))]
  apply congrArg (PMF.bind (preparedHardwireLaw (sourcePreparedSkEnc P) (lam,N,crs,[],i,mu)))
  funext w
  simp only [PMF.map]
  rw [PMF.bind_comm]
  rfl

theorem exactGarbChallengeWidth (P : Params) (H : HomEval) (lam N : ℕ)
    (crs : Str) (S : Finset ℕ) : (ppsChallengeInput P H lam N crs S).length = c46InLen P lam N := by
  simp [ppsChallengeInput,c46InLen,encMat,encVec,List.length_flatten,List.map_ofFn,
    Function.comp_def,AvoidPlast.fixedBits,Nat.mul_assoc]

end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins

abbrev GarbInputArgs := {v : ℕ × ℕ × Str × Finset ℕ // 1 ≤ v.2.1}

def garbInputCode (a : GarbInputArgs) : Str :=
  BeyondDS.tup [encNat a.val.1,encBin a.val.2.1,a.val.2.2.1,encSet a.val.2.2.2]

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice
open Polynomial

private theorem tupleBits_poly : Poly BeyondDS.tup := FiniteCoins.poly_tup
private theorem untupleBits_poly : Poly BeyondDS.untup := FiniteCoins.poly_untup
private theorem takeBits_poly {α : Type} [Coding α] {f : α → Str} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).take (n w)) :=
  FiniteCoins.poly_take_apply hf hn
private theorem dropBits_poly {α : Type} [Coding α] {f : α → Str} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).drop (n w)) :=
  FiniteCoins.poly_drop_apply hf hn
private theorem encNatLength_poly : Poly (fun xs : Str => encNat xs.length) := by
  have hp : Poly (fun xs : Str => xs.map (fun _ => true)) :=
    Poly.list_map (Automatic.Poly.const true) Poly.identity
  have he : Poly (fun xs : Str => xs.map (fun _ => true) ++ [false]) :=
    Poly.comp Poly.list_append (Poly.pair hp (Automatic.Poly.const [false]))
  simpa only [List.map_const',encNat] using he
private theorem decBin_eq_wordValue (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    change Nat.bit a (decBin as) = a.toNat+2*Word.value as
    rw [ih]
    cases a <;> simp [Nat.bit,Nat.add_comm]


/-- A two-output reactive step on a supplied fair-coin tape; the prefix and
both retained output fields use the exact published budget. -/
def reactiveStep (D : RestrictedDec.Adversary) (lam : ℕ) (state input tape : Str) : Str × Str :=
  let budget := D.p.eval lam
  let out := BeyondDS.untup (D.f (BeyondDS.tup [encNat lam,state,input,tape.take budget]))
  ((out.getD 0 []).take budget,(out.getD 1 []).take budget)

theorem reactiveStep_uniform (D : RestrictedDec.Adversary) (lam r : ℕ)
    (state input : Str) (hr : D.p.eval lam ≤ r) :
    (AvgPHETH.uniformDist r).map (reactiveStep D lam state input) = D.activate lam state input := by
  let cap := D.p.eval lam
  let run : Str → Str × Str := fun tape =>
    let out := BeyondDS.untup (D.f (BeyondDS.tup [encNat lam,state,input,tape]))
    ((out.getD 0 []).take cap,(out.getD 1 []).take cap)
  change (AvgPHETH.uniformDist r).map (run ∘ List.take cap) = _
  rw [← PMF.map_comp, FiniteCoins.uniformDist_take _ _ hr]
  unfold AvgPHETH.uniformDist RestrictedDec.Adversary.activate
  rw [PMF.map_comp]
  rfl

/-- Compile a reactive step with an explicit unary clock and arbitrary state. -/
theorem reactiveStep_poly (D : RestrictedDec.Adversary) (hD : Poly D.f) :
    Poly (fun a : Str × Str × Str × Str => reactiveStep D a.1.length a.2.1 a.2.2.1 a.2.2.2) := by
  let Budget : (Str × Str × Str × Str) → ℕ := fun a => D.p.eval a.1.length
  have hBudget : Poly Budget := Poly.comp (f := D.p.eval) (FiniteCoins.poly_eval_nat D.p) (by fun_prop)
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

namespace PPSLattice.ReactiveTape
def nativeField (i : ℕ) (s : Str) : Str := (BeyondDS.untup s).getD i []

@[local fun_prop] theorem nativeField_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

@[local fun_prop] theorem nativeBits_poly : Poly decBin :=
  ⟨poly_wordValue.program.congr _ (fun w => (decBin_eq_wordValue w).symm)⟩

@[local fun_prop] theorem nativeGetD_poly (i : ℕ) : Poly (fun w : Str => w.getD i false) :=
  Poly.list_getD_comp false Poly.identity (Automatic.Poly.const i)

def nativeTag (b : Bool) (w : Str) : Bool :=
  decide (w.length = 2) && !(w.getD 0 false) && decide (w.getD 1 false = b)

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

def validNativeQuery (p : ℕ × ℕ × ℕ × Str × ℕ) : Bool :=
  decide (p.2.2.1 ∈ Finset.Icc 1 p.1 ∧ p.2.2.1 ≠ p.2.1 ∧ p.2.2.2.1.length = p.2.2.2.2)

@[local fun_prop] theorem validNativeQuery_poly : Poly validNativeQuery := by
  have h : Poly (fun p : ℕ × ℕ × ℕ × Str × ℕ =>
      decide (1 ≤ p.2.2.1) && decide (p.2.2.1 ≤ p.1) &&
        !(decide (p.2.2.1 = p.2.1)) && decide (p.2.2.2.1.length = p.2.2.2.2)) := by
    fun_prop
  exact ⟨h.program.congr _ (fun p => by simp [validNativeQuery,Finset.mem_Icc,Bool.and_assoc])⟩

def nativeSetBad (N : ℕ) (w : Str) : Bool := !(decide (1 ≤ decBin w) && decide (decBin w ≤ N))

def nativeSetMatches (istar : ℕ) (w : Str) : Bool := decide (decBin w = istar)

abbrev NativeSetInput := ℕ × ℕ × Bool × Str

def validNativeSet (p : NativeSetInput) : Bool :=
  let S := BeyondDS.untup p.2.2.2
  let inRange := (S.filter (nativeSetBad p.1)).isEmpty
  let chosen := !(S.filter (nativeSetMatches p.2.1)).isEmpty
  inRange && (if p.2.2.1 then !chosen else chosen)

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

def nativeContext (clock N istar payload aux context : Str) : Str :=
  BeyondDS.tup [clock,N,istar,payload,aux,context]

/-- One transition after the first adversary activation. The tape arguments
are independently sampled extra coins, terminal-activation coins, and a fair fallback. -/
private theorem nativeBoolIte {α β : Type} [Coding α] [Coding β]
    {test : α → Bool} {f g : α → β} (ht : Poly test) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => if test x then f x else g x) :=
  Poly.ite_prop (show Poly (fun x => decide (test x = true)) by simpa using ht) hf hg

abbrev NativeAfterInput := Str × ℕ × ℕ × Bool × Str × ℕ × (Str × Str) × Str × Str × Bool
end PPSLattice.ReactiveTape


open QAlgorithms.Complexity Polynomial OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice.FiniteCoins

abbrev GarbReplayStep := Str × Str × Str × Str

/-- Native components of the garbling controller. Under canonical requests, the three
sampling components use prefixes of the supplied fair tape. -/
structure GarbReplayOps where
  dimensions : Str → Str
  boot : Str × Str → Str
  circuit : Str × Str → Str
  inputWord : Str → Str
  equivocate : Str × Str → Str
  evalPRF : Str → Str

structure GarbReplayOps.Poly (ops : GarbReplayOps) : Prop where
  dimensions : Automatic.Poly ops.dimensions
  boot : Automatic.Poly ops.boot
  circuit : Automatic.Poly ops.circuit
  inputWord : Automatic.Poly ops.inputWord
  equivocate : Automatic.Poly ops.equivocate
  evalPRF : Automatic.Poly ops.evalPRF

def fword (i : ℕ) (w : Str) : Str := (BeyondDS.untup w).getD i []

@[local fun_prop] private theorem fword_poly (i : ℕ) : Poly (fword i) := by
  unfold fword
  fun_prop

@[local fun_prop] private theorem fword_comp_poly {α : Type} [Coding α] {f : α → Str}
    (h : Poly f) (i : ℕ) : Poly (fun a => fword i (f a)) := Poly.comp (fword_poly i) h

@[local fun_prop] private theorem srcTag_poly (b : Bool) : Poly (ReactiveTape.nativeTag b) :=
  ReactiveTape.nativeTag_poly b

@[local fun_prop] private theorem goodQuery_poly : Poly ReactiveTape.validNativeQuery :=
  ReactiveTape.validNativeQuery_poly

@[local fun_prop] private theorem goodSet_poly : Poly ReactiveTape.validNativeSet :=
  ReactiveTape.validNativeSet_poly

@[local fun_prop] private theorem canonicalSet_poly : Poly canonicalSetWire := canonicalSetWire_poly

private theorem replayXor_poly : Poly (fun x : Str × Str => xorStr x.1 x.2) := by
  let β := Bool × Bool
  have hX : Poly (fun a : β => xor a.1 a.2) := ⟨PolyProgram.boolXor⟩
  have hMap : Poly (fun x : Str × Str => (x.1.zip x.2).map (fun a : β => xor a.1 a.2)) :=
    Poly.list_map (f := fun (_ : Str × Str) (v : β) => xor v.1 v.2)
      (as := fun x : Str × Str => x.1.zip x.2) (Poly.comp (f := fun a : β => xor a.1 a.2) hX Poly.snd) Poly.list_zip
  refine ⟨hMap.program.congr _ ?_⟩
  rintro ⟨l,r⟩
  exact List.map_zip_eq_zipWith

@[local fun_prop] private theorem xor_comp_poly {α : Type} [Coding α] {f g : α → Str}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => xorStr (f a) (g a)) :=
  Poly.comp (f := fun x : Str × Str => xorStr x.1 x.2) replayXor_poly (Poly.pair hf hg)

def garbQueryWord (c : Str) : Str := BeyondDS.tup [[false,false],c]
def garbInputWord (x : Str) : Str := BeyondDS.tup [[false,true],x]
def garbCircuitWord (c : Str) : Str := BeyondDS.tup [[true,false],c]
def garbGuessWord (guess : Bool) : Str := BeyondDS.tup [[true,true],[guess]]

def garbFinishFair : Str × Str := ([],garbGuessWord false)
def dummyFigure : RestrictedDec.Circuit := ⟨[],[0]⟩

theorem garbQueryWord_eq (C : RestrictedDec.Circuit) : decGMove (garbQueryWord C.code) = .query (some C) := by
  simp [garbQueryWord,decGMove,garb_decCircuit_code]

theorem garbEmptyQuery_eq : decGMove (garbQueryWord []) = .query none := by
  rfl

theorem garbInputWord_eq (x : Str) : decGMove (garbInputWord x) = .input x := by
  simp [garbInputWord,decGMove]

theorem garbCircuitWord_eq (C : RestrictedDec.Circuit) : decGMove (garbCircuitWord C.code) = .circ (some C) := by
  simp [garbCircuitWord,decGMove,garb_decCircuit_code]

theorem garbGuessWord_eq (b : Bool) : decGMove (garbGuessWord b) = .guess b := by
  simp [garbGuessWord,decGMove]

private def firstMoveValid (payload : Bool) (lam : ℕ) (r : Str) : Bool :=
  let N := decBin (fword 0 r)
  let i := decBin (fword 1 r)
  decide (1 ≤ i) && decide (i ≤ N) && (!payload || decide ((fword 2 r).length = lam))

private theorem firstMoveValid_poly (payload : Bool) :
    Poly (fun x : ℕ × Str => firstMoveValid payload x.1 x.2) := by
  unfold firstMoveValid
  fun_prop

theorem firstMoveValid_eq (payload : Bool) (lam : ℕ) (r : Str) :
    firstMoveValid payload lam r = decide (decBin (fword 1 r) ∈ Finset.Icc 1 (decBin (fword 0 r)) ∧
      (payload=true → (fword 2 r).length=lam)) := by
  cases payload <;> simp [firstMoveValid,Finset.mem_Icc,Bool.and_assoc]

/-- Read the PPS adversary's initial move, retain its state, and request garbling setup
with the exact public input width and size bound. -/
def garbReplayStart (A : RestrictedDec.Adversary) (ops : GarbReplayOps) (payload : Bool)
    (a : Str × Str) : Str × Str :=
  let lam := (a.1.drop 1).length
  let r := reactiveStep A lam [] (BeyondDS.tup []) a.2
  if firstMoveValid payload lam r.2 then
    let N := encBin (decBin (fword 0 r.2))
    let i := encBin (decBin (fword 1 r.2))
    let dims := ops.dimensions (BeyondDS.tup [a.1,N])
    let ell := fword 2 dims
    (BeyondDS.tup [encBin 0,N,i,fword 2 r.2,r.1,ell],BeyondDS.tup [fword 1 dims,ell])
  else ([],[])

private theorem reactive_comp_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    {α : Type} [Coding α] {clock s input tape : α → Str}
    (hc : Poly clock) (hs : Poly s) (hi : Poly input) (ht : Poly tape) :
    Poly (fun x => reactiveStep A (clock x).length (s x) (input x) (tape x)) :=
  Poly.comp (f := fun x : GarbReplayStep => reactiveStep A x.1.length x.2.1 x.2.2.1 x.2.2.2)
    (reactiveStep_poly A hA) (Poly.pair hc (Poly.pair hs (Poly.pair hi ht)))

theorem garbReplayStart_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (ops : GarbReplayOps) (hops : ops.Poly) (payload : Bool) : Poly (garbReplayStart A ops payload) := by
  let clock (a : Str × Str) := a.1.drop 1
  have hClock : Poly clock := by unfold clock; fun_prop
  let r (a : Str × Str) := reactiveStep A (clock a).length [] (BeyondDS.tup []) a.2
  have hr : Poly r := reactive_comp_poly A hA hClock (by fun_prop) (by fun_prop) Poly.snd
  let N (a : Str × Str) := encBin (decBin (fword 0 (r a).2))
  have hN : Poly N := by unfold N; have hb : Poly encBin := ⟨PolyProgram.natAsList⟩; fun_prop
  let i (a : Str × Str) := encBin (decBin (fword 1 (r a).2))
  have hi : Poly i := by unfold i; have hb : Poly encBin := ⟨PolyProgram.natAsList⟩; fun_prop
  let dims (a : Str × Str) := ops.dimensions (BeyondDS.tup [a.1,N a])
  have hd : Poly dims := by unfold dims; have hx := hops.dimensions; fun_prop
  have hv : Poly (fun a => firstMoveValid payload (clock a).length (r a).2) :=
    Poly.comp (f := fun x : ℕ × Str => firstMoveValid payload x.1 x.2)
      (g := fun a : Str × Str => ((clock a).length,(r a).2)) (firstMoveValid_poly payload)
      (Poly.pair (Poly.comp Poly.list_length hClock) (Poly.comp Poly.snd hr))
  change Poly (fun a => if firstMoveValid payload (clock a).length (r a).2 then
    (BeyondDS.tup [encBin 0,N a,i a,fword 2 (r a).2,(r a).1,fword 2 (dims a)],
      BeyondDS.tup [fword 1 (dims a),fword 2 (dims a)]) else ([],[]))
  fun_prop

def replayContext (seed fields : Str) : Str :=
  BeyondDS.tup [fword 1 seed,fword 2 seed,fword 3 seed,fword 5 seed,fword 0 fields,
    fword 1 fields,fword 2 fields,fword 3 fields]

def garbBootStep (A : RestrictedDec.Adversary) (ops : GarbReplayOps) (a : GarbReplayStep) : Str × Str :=
  let packed := ops.boot (BeyondDS.tup [a.1,fword 1 a.2.1],a.2.2.2)
  let ctx := replayContext a.2.1 packed
  let fuel := List.replicate (A.p.eval (a.1.drop 1).length) false
  let input := BeyondDS.tup [fword 5 ctx, BeyondDS.tup [fword 4 ctx,fword 7 ctx]]
  (BeyondDS.tup [encBin 1,ctx,fuel,fword 4 a.2.1,input],garbQueryWord [])

private theorem garbBootStep_poly (A : RestrictedDec.Adversary) (ops : GarbReplayOps) (hops : ops.Poly) :
    Poly (garbBootStep A ops) := by
  let packed (a : GarbReplayStep) := ops.boot (BeyondDS.tup [a.1,fword 1 a.2.1],a.2.2.2)
  have hPacked : Poly packed := by unfold packed; have hp := hops.boot; fun_prop
  let ctx (a : GarbReplayStep) := replayContext a.2.1 (packed a)
  have hCtx : Poly ctx := by unfold ctx replayContext; fun_prop
  let fuel (a : GarbReplayStep) := List.replicate (A.p.eval (a.1.drop 1).length) false
  have hFuel : Poly fuel := Poly.comp (poly_falseClock_eval A.p) (by fun_prop)
  change Poly (fun a : GarbReplayStep =>
    (BeyondDS.tup [encBin 1,ctx a,fuel a,fword 4 a.2.1,
      BeyondDS.tup [fword 5 (ctx a),BeyondDS.tup [fword 4 (ctx a),fword 7 (ctx a)]]],garbQueryWord []))
  fun_prop

abbrev GarbActionInput := Str × Str × Str × Str × Str × Str

def activeFrame (ctx fuel state input : Str) : Str :=
  BeyondDS.tup [encBin 1,ctx,fuel,state,input]

def ordinaryFrame (ctx fuel state nonce : Str) : Str :=
  BeyondDS.tup [encBin 2,ctx,fuel,state,nonce]

def challengeInputFrame (ctx state circuitCode : Str) : Str :=
  BeyondDS.tup [encBin 3,ctx,state,circuitCode]

def challengeCircuitFrame (ctx state garbledInput : Str) : Str :=
  BeyondDS.tup [encBin 4,ctx,state,garbledInput]

def demoRequest (ell : Str) : Str × Str :=
  (BeyondDS.tup [encBin 5],garbInputWord ((ell.drop 1).map fun _ => false))

def garbAction (A : RestrictedDec.Adversary) (ops : GarbReplayOps) (payload : Bool)
    (a : GarbActionInput) : Str × Str :=
  let (lamWord,ctx,left,s,input,tape) := a
  let lam := (lamWord.drop 1).length
  let coins := tape.drop (A.p.eval lam)
  let next := reactiveStep A lam s input tape
  let move := next.2
  let tag := fword 0 move
  let recipient := decBin (fword 1 move)
  let n := decBin (fword 0 ctx)
  let target := decBin (fword 1 ctx)
  let after := left.drop 1
  if left.isEmpty then garbFinishFair
  else if ReactiveTape.nativeTag false tag then
    let message := fword 2 move
    if ReactiveTape.validNativeQuery (n,target,recipient,message,lam) then
      let nonce := coins.take lam
      if nativeBitEquality (nonce,fword 4 ctx) then demoRequest (fword 3 ctx)
      else
        let code := ops.circuit (BeyondDS.tup [lamWord,fword 0 ctx,fword 5 ctx,[],encBin recipient,message],coins.drop lam)
        (ordinaryFrame ctx after next.1 nonce,garbQueryWord code)
    else (activeFrame ctx after next.1 [],garbQueryWord [])
  else if ReactiveTape.nativeTag true tag && !after.isEmpty &&
      ReactiveTape.validNativeSet (n,target,payload,fword 1 move) then
    let message := if payload then fword 2 ctx else coins.take lam
    let code := ops.circuit (BeyondDS.tup [lamWord,fword 0 ctx,fword 5 ctx,[],fword 1 ctx,message],coins.drop lam)
    let x := ops.inputWord (BeyondDS.tup [lamWord,fword 0 ctx,fword 5 ctx,canonicalSetWire (fword 1 move)])
    (challengeInputFrame ctx next.1 code,garbInputWord x)
  else garbFinishFair

private theorem garbAction_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (ops : GarbReplayOps) (hops : ops.Poly) (payload : Bool) : Poly (garbAction A ops payload) := by
  have hCircuit := hops.circuit
  have hInput := hops.inputWord
  have hb : Poly encBin := ⟨PolyProgram.natAsList⟩
  have hEval := poly_eval_nat A.p
  have hEq := nativeBitEquality_poly
  have hNext : Poly (fun a : GarbActionInput =>
      reactiveStep A (a.1.drop 1).length a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
    reactive_comp_poly A hA (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold garbAction
  dsimp only
  simp only [garbFinishFair,ordinaryFrame,activeFrame,challengeInputFrame,garbInputWord,garbQueryWord,demoRequest]
  fun_prop

def deliverFinal (A : RestrictedDec.Adversary) (ops : GarbReplayOps) (a : GarbReplayStep) : Str × Str :=
  let (lamWord,frame,circuit,tape) := a
  let ctx := fword 1 frame
  let target := xorStr (fword 7 ctx) circuit
  let lam := (lamWord.drop 1).length
  let sk := ops.equivocate (BeyondDS.tup [fword 6 ctx,target],tape.drop (A.p.eval lam))
  let r := reactiveStep A lam (fword 2 frame) (BeyondDS.tup [sk,fword 3 frame]) tape
  let tag := fword 0 r.2
  if ReactiveTape.nativeTag false tag || ReactiveTape.nativeTag true tag then ([],garbInputWord [])
  else ([],garbGuessWord ((fword 1 r.2).getD 0 false))

private theorem deliverFinal_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (ops : GarbReplayOps) (hops : ops.Poly) : Poly (deliverFinal A ops) := by
  have hEval := poly_eval_nat A.p
  let sk (a : GarbReplayStep) := ops.equivocate
    (BeyondDS.tup [fword 6 (fword 1 a.2.1),xorStr (fword 7 (fword 1 a.2.1)) a.2.2.1],
        a.2.2.2.drop (A.p.eval (a.1.drop 1).length))
  have hSk : Poly sk := by unfold sk; have hg := hops.equivocate; fun_prop
  let r (a : GarbReplayStep) :=
    reactiveStep A (a.1.drop 1).length (fword 2 a.2.1)
      (BeyondDS.tup [sk a,fword 3 a.2.1]) a.2.2.2
  have hr : Poly r := reactive_comp_poly A hA (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  change Poly (fun a => if ReactiveTape.nativeTag false (fword 0 (r a).2) ||
    ReactiveTape.nativeTag true (fword 0 (r a).2) then ([],garbInputWord [])
    else ([],garbGuessWord ((fword 1 (r a).2).getD 0 false)))
  unfold garbInputWord garbGuessWord
  fun_prop

/-- The reactive driver. Every ordinary valid query is sent to the challenger’s circuit
garbling oracle. The single authorized set selection sends the native input and challenge
circuit. A collision uses a valid dummy input/circuit pair before issuing a false guess. -/
def garbReplayStep (A : RestrictedDec.Adversary) (ops : GarbReplayOps) (payload : Bool)
    (a : GarbReplayStep) : Str × Str :=
  let (lam,frame,input,tape) := a
  let phase := decBin (fword 0 frame)
  let ctx := fword 1 frame
  if frame.isEmpty then garbReplayStart A ops payload (lam,tape)
  else if phase=0 then garbBootStep A ops a
  else if phase=1 then garbAction A ops payload (lam,ctx,fword 2 frame,fword 3 frame,fword 4 frame,tape)
  else if phase=2 then
    let t := fword 4 frame
    let mask := ops.evalPRF (BeyondDS.tup [fword 6 ctx,t])
    let reply := BeyondDS.tup [t,xorStr mask input]
    garbAction A ops payload (lam,ctx,fword 2 frame,fword 3 frame,reply,tape)
  else if phase=3 then (challengeCircuitFrame ctx (fword 2 frame) input,garbCircuitWord (fword 3 frame))
  else if phase=4 then deliverFinal A ops a
  else if phase=5 then (BeyondDS.tup [encBin 6],garbCircuitWord dummyFigure.code)
  else ([],garbGuessWord false)

theorem garbReplayStep_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (ops : GarbReplayOps) (hops : ops.Poly) (payload : Bool) : Poly (garbReplayStep A ops payload) := by
  let start (a : GarbReplayStep) := garbReplayStart A ops payload (a.1,a.2.2.2)
  have hs : Poly start := Poly.comp (garbReplayStart_poly A hA ops hops payload) (by fun_prop)
  let ctx (a : GarbReplayStep) := fword 1 a.2.1
  have hctx : Poly ctx := by unfold ctx; fun_prop
  let normal (a : GarbReplayStep) :=
    garbAction A ops payload (a.1,ctx a,fword 2 a.2.1,fword 3 a.2.1,fword 4 a.2.1,a.2.2.2)
  have hn : Poly normal := Poly.comp (garbAction_poly A hA ops hops payload) (by fun_prop)
  let reply (a : GarbReplayStep) :=
    BeyondDS.tup [fword 4 a.2.1,xorStr (ops.evalPRF (BeyondDS.tup [fword 6 (ctx a),fword 4 a.2.1])) a.2.2.1]
  have hr : Poly reply := by unfold reply; have he := hops.evalPRF; fun_prop
  let normal' (a : GarbReplayStep) :=
    garbAction A ops payload (a.1,ctx a,fword 2 a.2.1,fword 3 a.2.1,reply a,a.2.2.2)
  have hn' : Poly normal' := Poly.comp (garbAction_poly A hA ops hops payload) (by fun_prop)
  have hb := garbBootStep_poly A ops hops
  have hf := deliverFinal_poly A hA ops hops
  change Poly (fun a : GarbReplayStep =>
    if a.2.1.isEmpty then start a
    else if decBin (fword 0 a.2.1)=0 then garbBootStep A ops a
    else if decBin (fword 0 a.2.1)=1 then normal a
    else if decBin (fword 0 a.2.1)=2 then normal' a
    else if decBin (fword 0 a.2.1)=3 then
      (challengeCircuitFrame (ctx a) (fword 2 a.2.1) a.2.2.1,garbCircuitWord (fword 3 a.2.1))
    else if decBin (fword 0 a.2.1)=4 then deliverFinal A ops a
    else if decBin (fword 0 a.2.1)=5 then (BeyondDS.tup [encBin 6],garbCircuitWord dummyFigure.code)
    else ([],garbGuessWord false))
  unfold challengeCircuitFrame garbCircuitWord garbGuessWord
  fun_prop

/-- Turn the native driver into a reactive adversary. The explicit polynomial caps
its retained state and requests and supplies fresh coin tape in each activation. -/
def garbReplayAdversary (A : RestrictedDec.Adversary) (ops : GarbReplayOps) (payload : Bool)
    (budget : Polynomial ℕ) : RestrictedDec.Adversary where
  p := budget
  f := fun input => let r := garbReplayStep A ops payload (fword 0 input,fword 1 input,fword 2 input,fword 3 input)
    BeyondDS.tup [r.1,r.2]

theorem garbReplayAdversary_valid (A : RestrictedDec.Adversary) (hA : A.Valid)
    (ops : GarbReplayOps) (hops : ops.Poly) (payload : Bool) (budget : Polynomial ℕ) :
    (garbReplayAdversary A ops payload budget).Valid := by
  apply stock_of_listPoly
  have hNative := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hA
  have h := garbReplayStep_poly A hNative ops hops payload
  let r (w : Str) := garbReplayStep A ops payload (fword 0 w,fword 1 w,fword 2 w,fword 3 w)
  have hr : Poly r := Poly.comp h (by fun_prop)
  change Poly (fun w => BeyondDS.tup [(r w).1,(r w).2])
  fun_prop

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.FiniteCoins

/-- Finite initialization of the garbling replay. The garbling key stays at the challenger. -/
noncomputable def finiteGarbBootLaw (P : Params) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : SEPRF) (G : Garb) (a : C46Input) : PMF Str :=
  let L := c46L P sC G a.lam a.N
  (AvgPHETH.uniformDist a.lam).bind fun nonce =>
    (construction46FiniteGSetup P a.lam a.N).bind fun crs =>
      (F.sim1 a.lam L nonce).bind fun eqKey =>
        (AvgPHETH.uniformDist L).map fun mask => BeyondDS.tup [nonce,crs,eqKey,mask]

private def garbBootFields (w : Str) : List Str := BeyondDS.untup ((BeyondDS.untup w).getD 0 [])

private def garbBootNonceWidth (w : Str) : Str := (BeyondDS.untup w).getD 0 []

private def garbBootSim1Code (measure : Str → Str) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let ctx := fs.getD 0 []
  let first := BeyondDS.untup (fs.getD 1 [])
  BeyondDS.tup [(garbBootFields w).getD 0 [],measure ctx,first.getD 0 []]

private def garbBootMaskWidth (measure : Str → Str) (w : Str) : Str :=
  measure ((BeyondDS.untup w).getD 0 [])

private def garbBootJoin (w : Str × Str) : Str :=
  let fst := BeyondDS.untup ((BeyondDS.untup w.1).getD 1 [])
  let snd := BeyondDS.untup w.2
  BeyondDS.tup [fst.getD 0 [],fst.getD 1 [],snd.getD 0 [],snd.getD 1 []]

private theorem garbBootJoin_poly : Poly garbBootJoin := by unfold garbBootJoin; fun_prop

theorem garbBoot_ppt (P : Params) (c : ℕ) (hP : P.Valid c)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (F : SEPRF) (hF : F.Efficient) (G : Garb)
    (hWidth : PolyTimeOn C46Input.code (fun a => encNat (c46L P sC G a.lam a.N))) :
    PPTSampler C46Input.code (finiteGarbBootLaw P sC F G) := by
  let nLaw (a : C46Input) := AvgPHETH.uniformDist a.lam
  let cLaw (a : C46Input) := construction46FiniteGSetup P a.lam a.N
  let base (a : C46Input × Str) := BeyondDS.tup [a.1.code,a.2]
  let L (a : C46Input) := c46L P sC G a.lam a.N
  let simCode (a : C46Input × Str) :=
    BeyondDS.tup [encNat a.1.lam,encNat (L a.1),(BeyondDS.untup a.2).getD 0 []]
  let simLaw (a : C46Input × Str) := F.sim1 a.1.lam (L a.1) ((BeyondDS.untup a.2).getD 0 [])
  let maskLaw (a : C46Input × Str) := AvgPHETH.uniformDist (L a.1)
  have hNonce : PPTSampler C46Input.code nLaw := by
    apply pptSampler_uniform_of_unary
    refine ⟨garbBootNonceWidth,stock_of_listPoly (by unfold garbBootNonceWidth; fun_prop),?_⟩
    intro a
    simp [garbBootNonceWidth,C46Input.code]
  have hCRS : PPTSampler C46Input.code cLaw := by
    obtain ⟨M,p,hM,he⟩ := pptSampler_construction46FiniteGSetup P c hP
    exact ⟨M,p,hM,fun a => he (a.lam,a.N)⟩
  obtain ⟨width,hW,hw⟩ := hWidth
  have hWidthNative := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hW
  have hSimPre : PolyTimeOn base simCode := by
    refine ⟨garbBootSim1Code width,stock_of_listPoly (by unfold garbBootSim1Code garbBootFields; fun_prop),?_⟩
    rintro ⟨a,w⟩
    have h' : width (C46Input.code a) = encNat (L a) := hw a
    simp [garbBootSim1Code,garbBootFields,base,simCode,C46Input.code] at h' ⊢
    rw [h']
  have hSim : PPTSampler simCode simLaw := by
    obtain ⟨M,p,hM,he⟩ := hF.2.2.1
    exact ⟨M,p,hM,fun a => he (a.1.lam,L a.1,(BeyondDS.untup a.2).getD 0 [])⟩
  have hMask : PPTSampler base maskLaw := by
    apply pptSampler_uniform_of_unary
    refine ⟨garbBootMaskWidth width,stock_of_listPoly (by unfold garbBootMaskWidth; fun_prop),?_⟩
    intro a
    simpa [garbBootMaskWidth,base] using hw a.1
  have hFirst := pptSampler_tuple_two _ _ _ hNonce hCRS
  have hTail := pptSampler_tuple_two _ _ _ (pptSampler_recode base simCode simLaw hSimPre hSim) hMask
  let tail (a : C46Input) (w : Str) := ((simLaw (a,w)).bind fun l =>
    (maskLaw (a,w)).map fun r => BeyondDS.tup [l,r]).map (fun r => garbBootJoin (base (a,w),r))
  have hTail' : PPTSampler (fun x : C46Input × Str => BeyondDS.tup [x.1.code,x.2])
      (fun x => tail x.1 x.2) := pptSampler_map_code garbBootJoin garbBootJoin_poly hTail
  have h := pptSampler_bind C46Input.code _ tail hFirst hTail' 
  convert h using 1
  funext a
  simp [finiteGarbBootLaw,garbBootJoin,base,tail,nLaw,cLaw,simLaw,maskLaw,L,PMF.bind_bind,PMF.bind_map,
    PMF.map_bind,PMF.map_comp,Function.comp_def]

/-- An exact fair-coin sampler on typed inputs becomes a native draw on an externally
provided tape, with a prefix of the correct size. -/
def samplerOnTape (M : Str → Str) (p : Polynomial ℕ) (a : Str × Str) : Str :=
  M (BeyondDS.tup [a.1,a.2.take (p.eval a.1.length)])

theorem samplerOnTape_poly (M : Str → Str) (p : Polynomial ℕ) (hM : PolyTimeComputable M) :
    Poly (samplerOnTape M p) := by
  have h := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  have hp := poly_eval_nat p
  unfold samplerOnTape
  fun_prop

theorem samplerOnTape_law {ι : Type} (code : ι → Str) (law : ι → PMF Str)
    (M : Str → Str) (p : Polynomial ℕ)
    (he : ∀ a, law a = (PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map
      (fun c => M (BeyondDS.tup [code a,List.ofFn c]))) (a : ι) (budget : ℕ)
    (hBudget : p.eval (code a).length ≤ budget) :
    (AvgPHETH.uniformDist budget).map (fun tape => samplerOnTape M p (code a,tape)) = law a := by
  simp only [samplerOnTape]
  rw [show (fun tape => M (BeyondDS.tup [code a,List.take (p.eval (code a).length) tape])) =
      (fun tape => M (BeyondDS.tup [code a,tape])) ∘ List.take (p.eval (code a).length) from rfl,
    ← PMF.map_comp,uniformDist_take _ _ hBudget,AvgPHETH.uniformDist,PMF.map_comp,he a]
  rfl

/-- Select the actual half-dozen native algorithms used by the garbling driver and
retain the exact input, parameter and fair-coin agreement for later replay proofs. -/
theorem actualGarbReplayOps (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (hF : F.Efficient) (G : Garb)
    (hG : G.Efficient) (hb : G.IsBlindGarb) :
    ∃ ops : GarbReplayOps, ∃ pBoot pCircuit pSim : Polynomial ℕ, ops.Poly ∧
      (∀ a : C46Input, ops.dimensions a.code = BeyondDS.tup [encNat a.lam,
        encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N)),
        encNat (c46InLen P a.lam a.N),encNat (c46OutLen P a.lam a.N)]) ∧
      (∀ (a : C46Input) b, pBoot.eval a.code.length ≤ b →
        (AvgPHETH.uniformDist b).map (fun tape => ops.boot (a.code,tape)) = finiteGarbBootLaw P sC F G a) ∧
      (∀ (a : SkEncInput) b, pCircuit.eval (skEncInputCode a).length ≤ b →
        (AvgPHETH.uniformDist b).map (fun tape => ops.circuit (skEncInputCode a,tape)) =
          (finiteFixedChallengeCircuit P K a).map RestrictedDec.Circuit.code) ∧
      (∀ a : GarbInputArgs, ops.inputWord (garbInputCode a) =
          ppsChallengeInput P H a.val.1 a.val.2.1 a.val.2.2.1 a.val.2.2.2) ∧
      (∀ key target b, pSim.eval (BeyondDS.tup [key,target]).length ≤ b →
        (AvgPHETH.uniformDist b).map (fun tape => ops.equivocate (BeyondDS.tup [key,target],tape)) =
          F.sim2 key target) ∧
      ∀ key nonce, ops.evalPRF (BeyondDS.tup [key,nonce]) = F.eval key nonce := by
  obtain ⟨dim,hDim,hd⟩ := construction46_dimension_codes_poly P c hP K sC hK
  obtain ⟨boot,pBoot,hBoot,hbF⟩ := garbBoot_ppt P c hP sC F hF G
    (construction46_garbled_length_poly P c hP K sC hK G hG hb)
  obtain ⟨cir,pCir,hCir,hcF⟩ := finiteFixedChallengeCircuit_ppt P c hP K sC hK
  obtain ⟨input,hInput,hi⟩ := ppsChallengeInput_polyTimeOn P c hP K sC H hH F
  obtain ⟨sim,pSim,hSim,hs⟩ := hF.2.2.2
  obtain ⟨eval,hEval,he⟩ := hF.2.1
  let ops : GarbReplayOps := ⟨dim,samplerOnTape boot pBoot,samplerOnTape cir pCir,input,samplerOnTape sim pSim,eval⟩
  refine ⟨ops,pBoot,pCir,pSim,⟨?_,?_,?_,?_,?_,?_⟩,hd,?_,?_,hi,?_,fun key nonce => he (key,nonce)⟩
  · exact PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hDim
  · exact samplerOnTape_poly _ _ hBoot
  · exact samplerOnTape_poly _ _ hCir
  · exact PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hInput
  · exact samplerOnTape_poly _ _ hSim
  · exact PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hEval
  · exact fun a b ha => samplerOnTape_law _ _ _ _ hbF a b ha
  · exact fun a b ha => samplerOnTape_law _ _ _ _ hcF a b ha
  · exact fun key target b ht => samplerOnTape_law _ _ _ _ hs (key,target) b ht

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace PPSLattice.FiniteCoins

private theorem runMiddle_finite_error (E I : PPS) (A : RestrictedDec.Adversary) (lam N : ℕ)
    (crs msk nonce : Str) (istar : ℕ) (payload : Bool)
    (keyF keyI : Finset ℕ → PMF Str) (ε : ℝ≥0∞)
    (hSK : ∀ i mu, EventApprox (E.skEnc lam N crs msk i mu) (I.skEnc lam N crs msk i mu) ε)
    (hKey : ∀ S, EventApprox (keyF S) (keyI S) ε) (fuel : ℕ) (state input : Str) :
    EventApprox (runMiddleHybrid E A lam N crs msk istar payload nonce keyF fuel state input)
      (runMiddleHybrid I A lam N crs msk istar payload nonce keyI fuel state input) ((fuel : ℝ≥0∞)*ε) := by
  induction fuel generalizing state input with
  | zero => exact EventApprox.refl _ _
  | succ fuel ih =>
    unfold runMiddleHybrid
    rw [ppsRunAbortQuery,ppsRunAbortQuery]
    apply EventApprox.bind_kernel
    intro reply
    cases hMove : decPMove reply.2 with
    | guess b => exact EventApprox.refl _ _
    | query i mu =>
      by_cases hQuery : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hQuery]
        have hAfter (ct : Str) :
            EventApprox
              (if decide (ciphertextNonce ct = nonce) then PMF.pure false else
                runMiddleHybrid E A lam N crs msk istar payload nonce keyF fuel reply.1 ct)
              (if decide (ciphertextNonce ct = nonce) then PMF.pure false else
                runMiddleHybrid I A lam N crs msk istar payload nonce keyI fuel reply.1 ct)
              ((fuel : ℝ≥0∞)*ε) := by
          by_cases hHit : ciphertextNonce ct = nonce
          · simp only [hHit,decide_true,if_true]
            exact EventApprox.refl _ _
          · simpa only [hHit,decide_false,Bool.false_eq_true,if_false] using ih reply.1 ct
        simpa only [Nat.cast_succ,add_mul,one_mul,add_comm ε,runMiddleHybrid] using
          (hSK i mu).bind hAfter
      · simp only [if_neg hQuery]
        exact EventApprox.weaken_here (ih reply.1 [])
          (mul_le_mul' (by exact_mod_cast Nat.le_succ fuel) le_rfl)
    | setS S =>
      by_cases hSet : S ⊆ Finset.Icc 1 N ∧
          ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos hSet]
        apply EventApprox.weaken_here ((hKey S).bind_input _)
        simpa only [one_mul] using
          (mul_le_mul' (by exact_mod_cast Nat.succ_pos fuel) le_rfl :
            (1:ℝ≥0∞)*ε ≤ ((fuel+1:ℕ):ℝ≥0∞)*ε)
      · simp only [if_neg hSet]
        exact EventApprox.refl _ _

/-- The complete blind-garbling hybrid with the finite setup and circuit sampling laws.
Garbling and the SEPRF replies have the same distributions as in the ideal hybrid. -/
noncomputable def finitePpsHybrid34 (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload simulated : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) : PMF Bool :=
  (A.activate lam [] (BeyondDS.tup [])).bind fun r =>
    let fs := BeyondDS.untup r.2
    let N := decBin (fs.getD 0 [])
    let istar := decBin (fs.getD 1 [])
    let muA := fs.getD 2 []
    if istar ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam) then
      let E := finiteConstruction46 P K sC H F G
      let q := P.q lam N
      let n := P.n lam N
      let L := c46L P sC G lam N
      (AvgPHETH.uniformDist lam).bind fun nonce =>
        (E.gsetup lam N).bind fun crs =>
          (G.setup lam (sC lam N n q) (c46InLen P lam N)).bind fun gk =>
            (F.sim1 lam L nonce).bind fun eqKey =>
              (AvgPHETH.uniformDist L).bind fun mask =>
                let mu := if payload then PMF.pure muA else AvgPHETH.uniformDist lam
                let keys := fun S =>
                  let x := ppsChallengeInput P H lam N crs S
                  (finiteChallengeCircuits P K lam N istar crs mu).bind fun C =>
                    (if simulated then G.sim gk x (C.eval x) else G.circGarb gk C).bind fun Ct =>
                      (F.sim2 eqKey (xorStr mask Ct)).map fun key => BeyondDS.tup [key,G.inpGarb gk x]
                runMiddleHybrid E A lam N crs (BeyondDS.tup [eqKey,gk]) istar payload nonce keys
                  (A.p.eval lam) r.1 (BeyondDS.tup [crs, BeyondDS.tup [nonce,mask]])
    else PMF.uniformOfFintype Bool

/-- Changing to the finite laws in the complete Hybrid 3–4 experiment incurs one setup error
and at most one bounded-coordinate substitution per PPS activation. -/
theorem finitePpsHybrid34_approx (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary)
    (start : ℕ) (hGuard : ∀ lam ≥ start, ∀ N ≥ 1, 4*P.B lam N+3 < P.q lam N) :
    ∃ p : Polynomial ℕ,
      NoisyOWMPC.Negligible (fun lam => ((p.eval lam : ℕ) : ℝ)*((2 : ℝ)^lam)⁻¹) ∧
      ∀ lam ≥ start, ∀ payload simulated,
        EventApprox (finitePpsHybrid34 P K sC H F G payload simulated A lam)
          (ppsHybrid34 P K sC H F G payload simulated A lam)
          ((↑(p.eval lam) : ℝ≥0∞)*coinError lam) := by
  obtain ⟨p,hCap⟩ := pps_field_and_dimension_polynomial P c hP A
  let e := p*p+A.p*(11*p)
  refine ⟨e,polynomial_times_inverse_pow_two_negligible e,?_⟩
  intro lam hlam payload simulated
  let eC := (↑(p.eval lam*p.eval lam) : ℝ≥0∞)*coinError lam
  let eS := (↑(11*p.eval lam) : ℝ≥0∞)*coinError lam
  have hRate : ((↑(e.eval lam) : ℝ≥0∞)*coinError lam) =
      eC+((A.p.eval lam : ℕ) : ℝ≥0∞)*eS := by
    simp only [e,eC,eS,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
    push_cast
    ring
  rw [hRate]
  unfold finitePpsHybrid34 ppsHybrid34
  apply eventApprox_bind_kernel_support
  intro req hReq
  let fs := BeyondDS.untup req.2
  let N := decBin (fs.getD 0 [])
  let i := decBin (fs.getD 1 [])
  let mu := fs.getD 2 []
  by_cases hOK : i ∈ Finset.Icc 1 N ∧ (payload=true → mu.length=lam)
  · have hN := (Finset.mem_Icc.mp hOK.1).1.trans (Finset.mem_Icc.mp hOK.1).2
    let n := P.n lam N
    let d := Nat.clog 2 N*P.m lam N
    obtain ⟨hFields,hn,_⟩ := hCap lam req hReq hN
    change n ≤ p.eval lam at hn
    change d+n*lam+lam ≤ p.eval lam at hFields
    have hd : d ≤ p.eval lam := by omega
    have hSmall : n+10*d+2*n*lam+3*lam ≤ 11*p.eval lam := by
      rw [Nat.mul_assoc]
      omega
    have hSRate : ((↑(n+10*d+2*n*lam+3*lam) : ℝ≥0∞)*coinError lam) ≤ eS :=
      mul_le_mul' (by exact_mod_cast hSmall) le_rfl
    have hc : EventApprox (construction46FiniteGSetup P lam N) ((construction46 P K sC H F G).gsetup lam N) eC :=
      EventApprox.weaken_here (finiteCRS_eventApprox P c hP K sC H F G lam N hN)
        (mul_le_mul' (by exact_mod_cast Nat.mul_le_mul hn hd) le_rfl)
    change EventApprox (if i ∈ Finset.Icc 1 N ∧ (payload=true → mu.length=lam) then _ else _)
        (if i ∈ Finset.Icc 1 N ∧ (payload=true → mu.length=lam) then _ else _) _
    simp only [if_pos hOK]
    apply EventApprox.bind_kernel
    intro nonce
    apply eventApprox_bind_support hc
    intro crs hCrs
    simp only [construction46,PMF.mem_support_map_iff] at hCrs
    obtain ⟨A₀,_,rfl⟩ := hCrs
    apply EventApprox.bind_kernel
    intro gk
    apply EventApprox.bind_kernel
    intro eqKey
    apply EventApprox.bind_kernel
    intro mask
    apply runMiddle_finite_error
    · exact fun j msg => EventApprox.weaken_here
        (construction46FiniteSkEnc_eventApprox P c hP K sC H F G lam N hN (hGuard lam hlam N hN)
          A₀ (BeyondDS.tup [eqKey,gk]) j msg) hSRate
    · intro S
      exact (EventApprox.weaken_here
        (finiteChallengeCircuits_eventApprox P c hP K lam N i hN (hGuard lam hlam N hN)
          A₀ (if payload then PMF.pure mu else AvgPHETH.uniformDist lam)) hSRate).bind_input _
  · change EventApprox (if i ∈ Finset.Icc 1 N ∧ (payload=true → mu.length=lam) then _ else _)
      (if i ∈ Finset.Icc 1 N ∧ (payload=true → mu.length=lam) then _ else _) _
    simp only [if_neg hOK]
    exact EventApprox.refl _ _

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PPSLattice.FiniteCoins

theorem garbReplayActivate_of_width (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (payload : Bool) (p : Polynomial ℕ) (lam : ℕ) (frame reply : Str)
    (hWidth : ∀ tape ∈ (AvgPHETH.uniformDist (p.eval lam)).support,
      let out := garbReplayStep A ops payload (encNat lam,frame,reply,tape)
      out.1.length ≤ p.eval lam ∧ out.2.length ≤ p.eval lam) :
    (garbReplayAdversary A ops payload p).activate lam frame reply =
      (AvgPHETH.uniformDist (p.eval lam)).map
        (fun tape => garbReplayStep A ops payload (encNat lam,frame,reply,tape)) := by
  simp only [RestrictedDec.Adversary.activate,garbReplayAdversary,AvgPHETH.uniformDist,PMF.map_comp,Function.comp_def,
    fword,BeyondDS.untup_tup_checked,List.getD_cons_succ,List.getD_cons_zero]
  apply congrArg (fun f =>
      (PMF.uniformOfFintype (Fin (p.eval lam) → Bool)).map f)
  funext c
  have ht : List.ofFn c ∈ (AvgPHETH.uniformDist (p.eval lam)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨c,PMF.mem_support_uniformOfFintype c,rfl⟩
  obtain ⟨h₀,h₁⟩ := hWidth (List.ofFn c) ht
  simp only [List.take_of_length_le h₀,List.take_of_length_le h₁]

theorem garbReplayActivate_deterministic (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (payload : Bool) (p : Polynomial ℕ) (lam : ℕ) (frame reply : Str) (out : Str × Str)
    (hOut : ∀ tape, garbReplayStep A ops payload (encNat lam,frame,reply,tape) = out)
    (h₀ : out.1.length ≤ p.eval lam) (h₁ : out.2.length ≤ p.eval lam) :
    (garbReplayAdversary A ops payload p).activate lam frame reply = PMF.pure out := by
  rw [garbReplayActivate_of_width A ops payload p lam frame reply (fun tape _ => hOut tape ▸ ⟨h₀,h₁⟩)]
  simp only [hOut]
  exact PMF.map_const _ _

theorem garbReplayDummyInputActivate (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (payload : Bool) (p : Polynomial ℕ) (lam : ℕ) (x : Str)
    (h₀ : (BeyondDS.tup [encBin 6]).length ≤ p.eval lam)
    (h₁ : (garbCircuitWord dummyFigure.code).length ≤ p.eval lam) :
    (garbReplayAdversary A ops payload p).activate lam (BeyondDS.tup [encBin 5]) x =
      PMF.pure (BeyondDS.tup [encBin 6],garbCircuitWord dummyFigure.code) := by
  apply garbReplayActivate_deterministic _ _ _ _ _ _ _ _ _ h₀ h₁
  intro tape
  have hNE : (BeyondDS.tup [encBin 5]).isEmpty = false := by decide
  simp only [garbReplayStep,hNE,Bool.false_eq_true,if_false,fword,
    BeyondDS.untup_tup_checked,List.getD_cons_zero,decBin_encBin_checked]
  rfl

theorem garbReplayDummyFinalActivate (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (payload : Bool) (p : Polynomial ℕ) (lam : ℕ) (Ct : Str)
    (h : (garbGuessWord false).length ≤ p.eval lam) :
    (garbReplayAdversary A ops payload p).activate lam (BeyondDS.tup [encBin 6]) Ct =
      PMF.pure ([],garbGuessWord false) := by
  apply garbReplayActivate_deterministic _ _ _ _ _ _ _ _ _ (Nat.zero_le _) h
  intro tape
  have hNE : (BeyondDS.tup [encBin 6]).isEmpty = false := by decide
  simp only [garbReplayStep,hNE,Bool.false_eq_true,if_false,fword,
    BeyondDS.untup_tup_checked,List.getD_cons_zero,decBin_encBin_checked]
  rfl

theorem garbReplayChallengeInputActivate (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (payload : Bool) (p : Polynomial ℕ) (lam : ℕ) (ctx state garbledInput : Str) (C : RestrictedDec.Circuit)
    (h₀ : (challengeCircuitFrame ctx state garbledInput).length ≤ p.eval lam)
    (h₁ : (garbCircuitWord C.code).length ≤ p.eval lam) :
    (garbReplayAdversary A ops payload p).activate lam (challengeInputFrame ctx state C.code) garbledInput =
      PMF.pure (challengeCircuitFrame ctx state garbledInput,garbCircuitWord C.code) := by
  apply garbReplayActivate_deterministic _ _ _ _ _ _ _ _ _ h₀ h₁
  intro tape
  have hNE : (challengeInputFrame ctx state C.code).isEmpty = false := by
    cases h : (challengeInputFrame ctx state C.code).isEmpty
    · rfl
    · have h' := List.isEmpty_iff_length_eq_zero.mp h
      simp [challengeInputFrame,BeyondDS.tup_length_eq] at h'
  simp only [garbReplayStep,fword,challengeInputFrame,hNE,Bool.false_eq_true,if_false,
    BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,decBin_encBin_checked]
  rfl

/-- The exact startup outputs for the external-challenger replay. -/
def semanticGarbStart (dims : ℕ → Str) (lam : ℕ) (payload : Bool) (r : Str × Str) : Str × Str :=
  let N := decBin (fword 0 r.2)
  let i := decBin (fword 1 r.2)
  let fields := dims N
  if i ∈ Finset.Icc 1 N ∧ (payload=true → (fword 2 r.2).length=lam) then
    (BeyondDS.tup [encBin 0,encBin N,encBin i,fword 2 r.2,r.1,fword 2 fields],
      BeyondDS.tup [fword 1 fields,fword 2 fields])
  else ([],[])

theorem garbReplayStart_uniform (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (payload : Bool) (lam budget : ℕ) (dims : ℕ → Str) (hBudget : A.p.eval lam ≤ budget)
    (hDims : ∀ N ≥ 1, ops.dimensions (BeyondDS.tup [encNat lam,encBin N]) = dims N) :
    (AvgPHETH.uniformDist budget).map (fun tape => garbReplayStart A ops payload (encNat lam,tape)) =
      (A.activate lam [] (BeyondDS.tup [])).map (semanticGarbStart dims lam payload) := by
  rw [← reactiveStep_uniform A lam budget [] (BeyondDS.tup []) hBudget,PMF.map_comp]
  apply congrArg (fun f => (AvgPHETH.uniformDist budget).map f)
  funext tape
  have hLam : ((encNat lam).drop 1).length=lam := by simp [encNat]
  simp only [garbReplayStart,semanticGarbStart,Function.comp_def,hLam,firstMoveValid_eq,decide_eq_true_eq]
  split
  · rename_i ha
    have hN := (Finset.mem_Icc.mp ha.1).1.trans (Finset.mem_Icc.mp ha.1).2
    rw [hDims _ hN]
  · rfl

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PPSLattice.FiniteCoins

/-- A fixed accepted PPS request and its public session material. The garbling key
does not occur in the driver context. -/
structure GarbReplayContext where
  lam : ℕ
  N : ℕ
  target : ℕ
  message : Str
  ell : ℕ
  nonce : Str
  crs : Str
  equivKey : Str
  mask : Str

def GarbReplayContext.code (c : GarbReplayContext) : Str :=
  BeyondDS.tup [encBin c.N,encBin c.target,c.message,encNat c.ell,c.nonce,c.crs,c.equivKey,c.mask]

def fuelWord (n : ℕ) : Str := List.replicate n false

def queryAccepts (ctx : GarbReplayContext) (i : ℕ) (mu : Str) : Prop :=
  i ∈ Finset.Icc 1 ctx.N ∧ i ≠ ctx.target ∧ mu.length = ctx.lam

def setAccepts (ctx : GarbReplayContext) (payload : Bool) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 ctx.N ∧ ((payload=true ∧ ctx.target ∉ S) ∨ (payload=false ∧ ctx.target ∈ S))

def replayReply (F : SEPRF) (ctx : GarbReplayContext) (t Ct : Str) : Str :=
  BeyondDS.tup [t,xorStr (F.eval ctx.equivKey t) Ct]

/-- Semantic oracle request made by one logical activation in the garbling replay. -/
noncomputable def garbProtocolAction (P : Params) (K : Str → RestrictedDec.Circuit)
    (H : HomEval) (A : RestrictedDec.Adversary) (ctx : GarbReplayContext) (payload : Bool) :
    ℕ → Str → Str → PMF (Str × Str)
  | 0, _, _ => PMF.pure garbFinishFair
  | n+1, s, input => by
    classical
    exact (A.activate ctx.lam s input).bind fun r =>
      match decPMove r.2 with
      | .guess _ => PMF.pure garbFinishFair
      | .query i mu =>
        if queryAccepts ctx i mu then
          (AvgPHETH.uniformDist ctx.lam).bind fun t =>
            if t = ctx.nonce then PMF.pure (demoRequest (encNat ctx.ell)) else
              (finiteFixedChallengeCircuit P K (ctx.lam,ctx.N,ctx.crs,[],i,mu)).map fun C =>
                (ordinaryFrame ctx.code (fuelWord n) r.1 t,garbQueryWord C.code)
        else PMF.pure (activeFrame ctx.code (fuelWord n) r.1 [],garbQueryWord [])
      | .setS S =>
        if setAccepts ctx payload S ∧ 0 < n then
          (finiteChallengeCircuits P K ctx.lam ctx.N ctx.target ctx.crs
            (if payload then PMF.pure ctx.message else AvgPHETH.uniformDist ctx.lam)).map fun C =>
            (challengeInputFrame ctx.code r.1 C.code,
              garbInputWord (ppsChallengeInput P H ctx.lam ctx.N ctx.crs S))
        else PMF.pure garbFinishFair

/-- The semantic last garbling activation samples the equivocated key and relays
the PPS adversary's final guess. Non-guesses yield the garbling game's fair answer. -/
noncomputable def garbProtocolFinish (F : SEPRF) (A : RestrictedDec.Adversary)
    (ctx : GarbReplayContext) (state garbledInput garbledCircuit : Str) : PMF (Str × Str) :=
  (F.sim2 ctx.equivKey (xorStr ctx.mask garbledCircuit)).bind fun key =>
    (A.activate ctx.lam state (BeyondDS.tup [key,garbledInput])).map fun r =>
      match decPMove r.2 with
      | .guess b => ([],garbGuessWord b)
      | _ => ([],garbInputWord [])

/-- These exact local activation equations are enough to replay the complete finite
interior of Hybrid 3–4 inside a published garbling game. -/
structure GarbProtocolActivation (P : Params) (K : Str → RestrictedDec.Circuit)
    (H : HomEval) (F : SEPRF) (A D : RestrictedDec.Adversary)
    (ctx : GarbReplayContext) (payload : Bool) (garbledInputCap : ℕ) : Prop where
  active (fuel : ℕ) (s w reply : Str) (hFuel : fuel ≤ A.p.eval ctx.lam) :
    D.activate ctx.lam (activeFrame ctx.code (fuelWord fuel) s w) reply =
      garbProtocolAction P K H A ctx payload fuel s w
  ordinary (fuel : ℕ) (s t Ct : Str) (hFuel : fuel ≤ A.p.eval ctx.lam) :
    D.activate ctx.lam (ordinaryFrame ctx.code (fuelWord fuel) s t) Ct =
      garbProtocolAction P K H A ctx payload fuel s (replayReply F ctx t Ct)
  challengeInput (s : Str) (C : RestrictedDec.Circuit) (x : Str)
      (hState : s.length ≤ A.p.eval ctx.lam) (hX : x.length ≤ garbledInputCap)
      (hC : C ∈ (finiteChallengeCircuits P K ctx.lam ctx.N ctx.target ctx.crs
        (if payload then PMF.pure ctx.message else AvgPHETH.uniformDist ctx.lam)).support) :
    D.activate ctx.lam (challengeInputFrame ctx.code s C.code) x =
      PMF.pure (challengeCircuitFrame ctx.code s x,garbCircuitWord C.code)
  challengeFinal (s x Ct : Str) :
    D.activate ctx.lam (challengeCircuitFrame ctx.code s x) Ct = garbProtocolFinish F A ctx s x Ct
  dummyInput (x : Str) :
    D.activate ctx.lam (BeyondDS.tup [encBin 5]) x =
      PMF.pure (BeyondDS.tup [encBin 6],garbCircuitWord dummyFigure.code)
  dummyFinal (Ct : Str) :
    D.activate ctx.lam (BeyondDS.tup [encBin 6]) Ct = PMF.pure ([],garbGuessWord false)

private theorem garbDummyAfterInput (G : Garb) (D : RestrictedDec.Adversary) (lam s ell : ℕ)
    (gk x garbledInput : Str) (simulated : Bool)
    (hInput : D.activate lam (BeyondDS.tup [encBin 5]) garbledInput =
      PMF.pure (BeyondDS.tup [encBin 6],garbCircuitWord dummyFigure.code))
    (hFinish : ∀ Ct, D.activate lam (BeyondDS.tup [encBin 6]) Ct = PMF.pure ([],garbGuessWord false))
    (n : ℕ) :
    garbRun G D lam s ell gk simulated (n+2) 1 x (BeyondDS.tup [encBin 5]) garbledInput = PMF.pure false := by
  have hSize : circSize dummyFigure ≤ s := Nat.zero_le _
  rw [show n+2=(n+1)+1 by omega,garbRun,hInput,PMF.pure_bind]
  simp only [garbCircuitWord_eq,true_and,if_pos hSize]
  have hEnd (Ct : Str) : garbRun G D lam s ell gk simulated (n+1) 2 x
      (BeyondDS.tup [encBin 6]) Ct = PMF.pure false := by
    rw [garbRun,hFinish,PMF.pure_bind]
    simp only [garbGuessWord_eq,if_true]
  simp only [hEnd,PMF.bind_const]

private theorem garbProtocolFinish_eval (F : SEPRF) (G : Garb) (A D : RestrictedDec.Adversary)
    (ctx : GarbReplayContext) (s : ℕ) (gk x state xG Ct : Str) (simulated : Bool) (n : ℕ)
    (h : D.activate ctx.lam (challengeCircuitFrame ctx.code state xG) Ct = garbProtocolFinish F A ctx state xG Ct) :
    garbRun G D ctx.lam s ctx.ell gk simulated (n+1) 2 x (challengeCircuitFrame ctx.code state xG) Ct =
      (F.sim2 ctx.equivKey (xorStr ctx.mask Ct)).bind fun key =>
        (A.activate ctx.lam state (BeyondDS.tup [key,xG])).bind fun r =>
          match decPMove r.2 with
          | .guess b => PMF.pure b
          | _ => PMF.uniformOfFintype Bool := by
  rw [garbRun,h]
  unfold garbProtocolFinish
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind (F.sim2 ctx.equivKey (xorStr ctx.mask Ct)))
  funext key
  rw [PMF.bind_map]
  apply congrArg (PMF.bind (A.activate ctx.lam state (BeyondDS.tup [key,xG])))
  funext r
  cases hm : decPMove r.2 <;> simp [hm,Function.comp_def,garbInputWord_eq,garbGuessWord_eq]

/-- Exact transition-by-transition agreement of the finite interior hybrid with the
garbling game, under the native driver's local activation equations. -/
theorem garbProtocol_middle_eq (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (G : Garb) (A D : RestrictedDec.Adversary)
    (ctx : GarbReplayContext) (payload simulated : Bool) (gk : Str)
    (garbledInputCap : ℕ) (hAct : GarbProtocolActivation P K H F A D ctx payload garbledInputCap)
    (hInputCap : ∀ S, (G.inpGarb gk (ppsChallengeInput P H ctx.lam ctx.N ctx.crs S)).length ≤ garbledInputCap)
    (hEll : ctx.ell = c46InLen P ctx.lam ctx.N)
    (hi : ctx.target ∈ Finset.Icc 1 ctx.N) (hMu : payload=true → ctx.message.length=ctx.lam)
    (A₀ : Matrix (Fin (P.n ctx.lam ctx.N)) (Fin (Nat.clog 2 ctx.N*P.m ctx.lam ctx.N)) (ZMod (P.q ctx.lam ctx.N)))
    (hCrs : ctx.crs = encMat (P.q ctx.lam ctx.N) A₀) (fuel spare : ℕ) (hSpare : 4 ≤ spare) :
    let E := finiteConstruction46 P K sC H F G
    let q := P.q ctx.lam ctx.N
    let size := sC ctx.lam ctx.N (P.n ctx.lam ctx.N) q
    let keys (S : Finset ℕ) :=
      let x := ppsChallengeInput P H ctx.lam ctx.N ctx.crs S
      (finiteChallengeCircuits P K ctx.lam ctx.N ctx.target ctx.crs
        (if payload then PMF.pure ctx.message else AvgPHETH.uniformDist ctx.lam)).bind fun C =>
        (if simulated then G.sim gk x (C.eval x) else G.circGarb gk C).bind fun Ct =>
          (F.sim2 ctx.equivKey (xorStr ctx.mask Ct)).map fun key =>
            BeyondDS.tup [key,G.inpGarb gk x]
    fuel ≤ A.p.eval ctx.lam → ∀ (s w frame response : Str),
      D.activate ctx.lam frame response = garbProtocolAction P K H A ctx payload fuel s w →
      garbRun G D ctx.lam size ctx.ell gk simulated (fuel+spare) 0 [] frame response =
        runMiddleHybrid E A ctx.lam ctx.N ctx.crs (BeyondDS.tup [ctx.equivKey,gk])
          ctx.target payload ctx.nonce keys fuel s w := by
  let E := finiteConstruction46 P K sC H F G
  let q := P.q ctx.lam ctx.N
  let size := sC ctx.lam ctx.N (P.n ctx.lam ctx.N) q
  let mu := if payload then PMF.pure ctx.message else AvgPHETH.uniformDist ctx.lam
  let keys (S : Finset ℕ) :=
    let x := ppsChallengeInput P H ctx.lam ctx.N ctx.crs S
    (finiteChallengeCircuits P K ctx.lam ctx.N ctx.target ctx.crs mu).bind fun C =>
      (if simulated then G.sim gk x (C.eval x) else G.circGarb gk C).bind fun Ct =>
        (F.sim2 ctx.equivKey (xorStr ctx.mask Ct)).map fun key =>
          BeyondDS.tup [key,G.inpGarb gk x]
  change _ → ∀ (s w frame response : Str), _ → garbRun G D ctx.lam size ctx.ell gk simulated _ 0 [] frame response =
    runMiddleHybrid E A ctx.lam ctx.N ctx.crs (BeyondDS.tup [ctx.equivKey,gk])
      ctx.target payload ctx.nonce keys fuel s w
  have hChallengeSize (C : RestrictedDec.Circuit)
      (hC : C ∈ (finiteChallengeCircuits P K ctx.lam ctx.N ctx.target ctx.crs mu).support) :
      circSize C ≤ size := by
    obtain ⟨msg,hMsg,hC⟩ := (PMF.mem_support_bind_iff _ _ _).1 hC
    have hLen : msg.length=ctx.lam := by
      cases h : payload
      · simp only [mu,h,Bool.false_eq_true,if_false] at hMsg
        exact garbFair_support_length hMsg
      · simp only [mu,h,if_true,PMF.mem_support_pure_iff] at hMsg
        rw [hMsg,hMu h]
    rw [hCrs] at hC
    exact finiteFixedChallengeCircuit_size P c hP K sC hK ctx.lam ctx.N ctx.target hi msg [] hLen A₀ C hC
  induction fuel with
  | zero =>
    intro hFuel s w frame response hFrame
    obtain ⟨rest,he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ spare by omega)
    rw [Nat.zero_add,he,show 1+rest=rest+1 by omega,garbRun,hFrame]
    simp [garbProtocolAction,garbFinishFair,garbGuessWord_eq,runMiddleHybrid,ppsRunAbortQuery]
  | succ fuel ih =>
    intro hFuel s w frame response hFrame
    rw [show fuel+1+spare=(fuel+spare)+1 by omega,garbRun,hFrame]
    unfold runMiddleHybrid
    rw [ppsRunAbortQuery]
    simp only [garbProtocolAction, PMF.bind_bind]
    apply key_bind_eq_on_support
    intro r hr
    have hState : r.1.length ≤ A.p.eval ctx.lam := by
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact List.length_take_le _ _
    have hSmaller : fuel ≤ A.p.eval ctx.lam := (Nat.le_succ fuel).trans hFuel
    cases hm : decPMove r.2 with
    | guess guess =>
      simp [garbFinishFair,garbGuessWord_eq]
    | query i msg =>
      by_cases hQuery : queryAccepts ctx i msg
      · have hq' : i ∈ Finset.Icc 1 ctx.N ∧ i ≠ ctx.target ∧ msg.length = ctx.lam := hQuery
        simp only [if_pos hQuery,if_pos hq']
        change _ = (construction46FiniteSkEnc P K F G
          (ctx.lam,ctx.N,ctx.crs,BeyondDS.tup [ctx.equivKey,gk],i,msg)).bind _
        rw [finiteOrdinaryCipher_law]
        simp only [PMF.bind_bind]
        apply congrArg (PMF.bind (AvgPHETH.uniformDist ctx.lam))
        funext t
        have hNonce (Ct : Str) : ciphertextNonce (replayReply F ctx t Ct) = t := by
          simp [replayReply,ciphertextNonce]
        by_cases hHit : t = ctx.nonce
        · simp only [if_pos hHit,PMF.pure_bind,demoRequest,garbInputWord_eq]
          have hx : (((encNat ctx.ell).drop 1).map fun _ => false).length = ctx.ell := by simp [encNat]
          simp only [hx,and_self,if_true]
          let demo := ((encNat ctx.ell).drop 1).map fun _ => false
          have hd := garbDummyAfterInput G D ctx.lam size ctx.ell gk demo (G.inpGarb gk demo) simulated
            (hAct.dummyInput (G.inpGarb gk demo)) hAct.dummyFinal (fuel+spare-2)
          rw [show fuel+spare-2+2 = fuel+spare by omega] at hd
          rw [hd]
          simp only [PMF.bind_map,Function.comp_def,ciphertextNonce,BeyondDS.untup_tup_checked,
            List.getD_cons_zero,hHit,decide_true,if_true,PMF.bind_const]
        · simp only [if_neg hHit,PMF.bind_map,Function.comp_def]
          apply key_bind_eq_on_support
          intro C hC
          have hBound : circSize C ≤ size := by
            rw [hCrs] at hC
            exact finiteFixedChallengeCircuit_size P c hP K sC hK ctx.lam ctx.N i hQuery.1 msg []
              hQuery.2.2 A₀ C hC
          simp only [garbQueryWord_eq,if_pos hBound]
          apply congrArg (PMF.bind (G.circGarb gk C))
          funext Ct
          have hR := ih hSmaller r.1 (replayReply F ctx t Ct) (ordinaryFrame ctx.code (fuelWord fuel) r.1 t) Ct
            (hAct.ordinary fuel r.1 t Ct hSmaller)
          simp only [runMiddleHybrid] at hR
          have he : ciphertextNonce (BeyondDS.tup [t,xorStr (F.eval ctx.equivKey t) Ct]) = t := hNonce Ct
          simp only [he,hHit,decide_false,if_false] 
          exact hR
      · have hn : ¬(i ∈ Finset.Icc 1 ctx.N ∧ i ≠ ctx.target ∧ msg.length = ctx.lam) := hQuery
        simp only [if_neg hQuery,if_neg hn,PMF.pure_bind,garbEmptyQuery_eq]
        exact ih hSmaller r.1 [] (activeFrame ctx.code (fuelWord fuel) r.1 []) [] (hAct.active fuel r.1 [] [] hSmaller)
    | setS S =>
      by_cases hSet : setAccepts ctx payload S
      · have he : S ⊆ Finset.Icc 1 ctx.N ∧
          ((payload=true ∧ ctx.target ∉ S) ∨ (payload=false ∧ ctx.target ∈ S)) := hSet
        simp only [if_pos he,hSet,true_and]
        cases fuel with
        | zero =>
          simp [garbFinishFair,garbGuessWord_eq,PMF.bind_const]
        | succ k =>
          simp only [Nat.succ_pos,if_true,PMF.bind_map,Function.comp_def]
          change _ = (keys S).bind _
          unfold keys
          simp only [PMF.bind_bind]
          apply key_bind_eq_on_support
          intro C hC
          have hSize := hChallengeSize C hC
          let x := ppsChallengeInput P H ctx.lam ctx.N ctx.crs S
          let xG := G.inpGarb gk x
          have hX : x.length = ctx.ell := (exactGarbChallengeWidth P H ctx.lam ctx.N ctx.crs S).trans hEll.symm
          have hX' : (ppsChallengeInput P H ctx.lam ctx.N ctx.crs S).length = ctx.ell := hX
          simp only [garbInputWord_eq,hX,hX',true_and,if_true]
          rw [show k+1+spare=(k+spare)+1 by omega,garbRun,hAct.challengeInput r.1 C xG hState (hInputCap S) hC,PMF.pure_bind]
          simp only [garbCircuitWord_eq,true_and,if_pos hSize]
          apply congrArg (PMF.bind (if simulated then G.sim gk x (C.eval x) else G.circGarb gk C))
          funext Ct
          have h := garbProtocolFinish_eval F G A D ctx size gk x r.1 xG Ct simulated (k+spare-1)
            (hAct.challengeFinal r.1 xG Ct)
          rw [show k+spare-1+1=k+spare by omega] at h
          rw [h,PMF.bind_map]
          rfl
      · have hn : ¬(S ⊆ Finset.Icc 1 ctx.N ∧
          ((payload=true ∧ ctx.target ∉ S) ∨ (payload=false ∧ ctx.target ∈ S))) := hSet
        simp [hSet,hn,garbFinishFair,garbGuessWord_eq]

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2900000

namespace PPSLattice.FiniteCoins

theorem decPMove_native (w : Str) :
    decPMove w = if ReactiveTape.nativeTag false (fword 0 w) then
      .query (decBin (fword 1 w)) (fword 2 w)
      else if ReactiveTape.nativeTag true (fword 0 w) then .setS (decSet (fword 1 w))
      else .guess ((fword 1 w).headD false) := by
  unfold decPMove
  change (match fword 0 w with
    | [false,false] => PMove.query (decBin (fword 1 w)) (fword 2 w)
    | [false,true] => PMove.setS (decSet (fword 1 w))
    | _ => PMove.guess ((fword 1 w).headD false)) = _
  generalize fword 0 w = tag
  cases tag with
  | nil => simp [ReactiveTape.nativeTag]
  | cons a rest =>
    cases rest with
    | nil => cases a <;> simp [ReactiveTape.nativeTag]
    | cons b rest => cases a <;> cases b <;> cases rest <;> simp [ReactiveTape.nativeTag]

private noncomputable def nativeReplayDraw (ops : GarbReplayOps) (ctx : GarbReplayContext)
    (payload : Bool) (n : ℕ) (r : Str × Str) (nonce tail : Str) : Str × Str := by
  classical
  exact match decPMove r.2 with
  | .guess _ => garbFinishFair
  | .query i msg =>
    if queryAccepts ctx i msg then
      if nonce = ctx.nonce then demoRequest (encNat ctx.ell) else
        let code := ops.circuit (skEncInputCode (ctx.lam,ctx.N,ctx.crs,[],i,msg),tail)
        (ordinaryFrame ctx.code (fuelWord n) r.1 nonce,garbQueryWord code)
    else (activeFrame ctx.code (fuelWord n) r.1 [],garbQueryWord [])
  | .setS S =>
    if setAccepts ctx payload S ∧ 0 < n then
      let msg := if payload then ctx.message else nonce
      let code := ops.circuit (skEncInputCode (ctx.lam,ctx.N,ctx.crs,[],ctx.target,msg),tail)
      let x := ops.inputWord (BeyondDS.tup [encNat ctx.lam,encBin ctx.N,ctx.crs,encSet S])
      (challengeInputFrame ctx.code r.1 code,garbInputWord x)
    else garbFinishFair

private theorem garbAction_split (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (ctx : GarbReplayContext) (payload : Bool) (n : ℕ) (s w first nonce tail : Str)
    (hFirst : first.length = A.p.eval ctx.lam) (hNonce : nonce.length = ctx.lam) :
    garbAction A ops payload (encNat ctx.lam,ctx.code,fuelWord (n+1),s,w,first ++ nonce ++ tail) =
      nativeReplayDraw ops ctx payload n (reactiveStep A ctx.lam s w first) nonce tail := by
  have hLam : ((encNat ctx.lam).drop 1).length = ctx.lam := by simp [encNat]
  have hDrop : (first ++ nonce ++ tail).drop (A.p.eval ctx.lam) = nonce ++ tail := by
    rw [List.append_assoc,← hFirst,List.drop_left]
  have hTake : (first ++ nonce ++ tail).take (A.p.eval ctx.lam) = first.take (A.p.eval ctx.lam) := by
    rw [List.append_assoc,← hFirst,List.take_left,List.take_length]
  have hStep : reactiveStep A ctx.lam s w (first ++ nonce ++ tail) = reactiveStep A ctx.lam s w first := by
    simp only [reactiveStep,hTake]
  have hTail : (nonce ++ tail).drop ctx.lam = tail := by rw [← hNonce,List.drop_left]
  have hWord : (nonce ++ tail).take ctx.lam = nonce := by rw [← hNonce,List.take_left]
  have hFuel : (fuelWord (n+1)).drop 1 = fuelWord n := rfl
  have hEmpty : (fuelWord n).isEmpty = !(decide (0<n)) := by
    cases n <;> simp [fuelWord]
  have hNotEmpty : (fuelWord (n+1)).isEmpty = false := by simp [fuelWord]
  simp only [garbAction,nativeReplayDraw,hLam,hDrop,hStep,hTail,hWord,hFuel,hEmpty,hNotEmpty,
    Bool.false_eq_true,if_false,GarbReplayContext.code,fword,
    BeyondDS.untup_tup_checked,List.getD_cons_succ,List.getD_cons_zero,
    decBin_encBin_checked,decPMove_native]
  let tag := (BeyondDS.untup (reactiveStep A ctx.lam s w first).2).getD 0 []
  by_cases hQ : ReactiveTape.nativeTag false tag = true
  · simp only [tag] at hQ
    simp only [hQ,if_true,ReactiveTape.validNativeQuery,queryAccepts,nativeBitEquality_eq,
      decide_eq_true_eq,skEncInputCode]
    split
    · split <;> simp_all only [if_pos,if_neg]
    · simp_all only [if_pos,if_neg,if_false]
  · simp only [tag] at hQ
    have hQf := Bool.eq_false_iff.mpr hQ
    simp only [hQf,Bool.false_eq_true,if_false]
    by_cases hS : ReactiveTape.nativeTag true tag = true
    · simp only [tag] at hS
      simp only [hQ,hS,if_false,if_true,Bool.true_and,Bool.not_not,Bool.and_eq_true,decide_eq_true_eq,
        ReactiveTape.validNativeSet_iff,skEncInputCode,canonicalSetWire_eq]
      let U := decSet ((BeyondDS.untup (reactiveStep A ctx.lam s w first).2).getD 1 [])
      have hc : (0<n ∧ (U ⊆ Finset.Icc 1 ctx.N ∧
          ((payload=true ∧ ctx.target ∉ U) ∨ (payload=false ∧ ctx.target ∈ U)))) ↔
          (setAccepts ctx payload U ∧ 0<n) := by unfold setAccepts; exact and_comm
      dsimp only [U] at hc
      try simp only [Bool.false_eq_true,if_false]
      split
      · rename_i hh
        rw [if_pos (hc.mp hh)]
      · rename_i hh
        rw [if_neg (mt hc.mpr hh)]
    · have hf : ReactiveTape.nativeTag true tag = false := Bool.eq_false_iff.mpr hS
      simp only [tag] at hf
      simp only [hQ,hf,Bool.false_eq_true,Bool.false_and,if_false]

/-- With enough fair bits for each supported circuit draw, one concrete native driver
activation induces exactly the protocol's semantic adaptive action. -/
theorem garbAction_uniform (P : Params) (K : Str → RestrictedDec.Circuit) (H : HomEval)
    (A : RestrictedDec.Adversary) (ops : GarbReplayOps) (ctx : GarbReplayContext)
    (payload : Bool) (n budget : ℕ) (s w : Str)
    (hN : 1 ≤ ctx.N) (hBudget : A.p.eval ctx.lam + ctx.lam ≤ budget)
    (hCircuit : ∀ i mu, queryAccepts ctx i mu ∨ (i=ctx.target ∧
        (mu.length=ctx.lam ∨ payload=true ∧ mu=ctx.message)) →
      (AvgPHETH.uniformDist (budget-(A.p.eval ctx.lam+ctx.lam))).map
          (fun tape => ops.circuit (skEncInputCode (ctx.lam,ctx.N,ctx.crs,[],i,mu),tape)) =
        (finiteFixedChallengeCircuit P K (ctx.lam,ctx.N,ctx.crs,[],i,mu)).map RestrictedDec.Circuit.code)
    (hInput : ∀ a : GarbInputArgs, ops.inputWord (garbInputCode a) =
        ppsChallengeInput P H a.val.1 a.val.2.1 a.val.2.2.1 a.val.2.2.2) :
    (AvgPHETH.uniformDist budget).map
        (fun tape => garbAction A ops payload (encNat ctx.lam,ctx.code,fuelWord (n+1),s,w,tape)) =
      garbProtocolAction P K H A ctx payload (n+1) s w := by
  classical
  let cap := A.p.eval ctx.lam
  let left := budget-(cap+ctx.lam)
  have hLen : budget = (cap+ctx.lam)+left := by omega
  conv_lhs => rw [hLen, ← uniformDist_bind_append,← uniformDist_bind_append cap ctx.lam]
  simp only [PMF.map_bind,PMF.bind_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
  have hAct := reactiveStep_uniform A ctx.lam cap s w (le_rfl : A.p.eval ctx.lam ≤ cap)
  rw [garbProtocolAction,← hAct,PMF.bind_map]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
  apply key_bind_eq_on_support
  intro first hFirst
  have hF : first.length = cap := garbFair_support_length hFirst
  let r := reactiveStep A ctx.lam s w first
  have hd : ∀ nonce ∈ (AvgPHETH.uniformDist ctx.lam).support,
      (AvgPHETH.uniformDist left).map
        (fun tail => garbAction A ops payload (encNat ctx.lam,ctx.code,fuelWord (n+1),s,w,first++nonce++tail)) =
      (AvgPHETH.uniformDist left).map (fun tail => nativeReplayDraw ops ctx payload n r nonce tail) := by
    intro nonce hn
    apply congrArg ((AvgPHETH.uniformDist left).map)
    funext tail
    exact garbAction_split A ops ctx payload n s w first nonce tail hF (garbFair_support_length hn)
  rw [key_bind_eq_on_support _ _ _ hd]
  change (_ : PMF (Str × Str)) = match decPMove r.2 with
    | .guess _ => _
    | .query i mu => _
    | .setS S => _
  have hConst (y : Str × Str) :
      (AvgPHETH.uniformDist left).map (fun _ => y) = PMF.pure y := PMF.map_const _ _
  cases hm : decPMove r.2 with
  | guess guess =>
    have hDraw (nonce : Str) : nativeReplayDraw ops ctx payload n r nonce = fun _ => garbFinishFair := by
      funext tail
      simp [nativeReplayDraw,hm]
    simp only [hDraw,hConst,PMF.bind_const]
  | query i mu =>
    by_cases hQ : queryAccepts ctx i mu
    · simp only [if_pos hQ,nativeReplayDraw,hm]
      apply key_bind_eq_on_support
      intro nonce hNonce
      by_cases hHit : nonce = ctx.nonce
      · simp [nativeReplayDraw,hm,hQ,hHit,hConst]
      · simp only [if_neg hHit,nativeReplayDraw,hm,if_pos hQ]
        rw [show (fun tail => (ordinaryFrame ctx.code (fuelWord n) r.1 nonce,
          garbQueryWord (ops.circuit (skEncInputCode (ctx.lam,ctx.N,ctx.crs,[],i,mu),tail)))) =
          (fun c => (ordinaryFrame ctx.code (fuelWord n) r.1 nonce,garbQueryWord c)) ∘
            (fun tail => ops.circuit (skEncInputCode (ctx.lam,ctx.N,ctx.crs,[],i,mu),tail)) by rfl]
        rw [← PMF.map_comp,hCircuit i mu (Or.inl hQ),PMF.map_comp]
        rfl
    · have hDraw (nonce : Str) : nativeReplayDraw ops ctx payload n r nonce =
          fun _ => (activeFrame ctx.code (fuelWord n) r.1 [],garbQueryWord []) := by
        funext tail
        simp [nativeReplayDraw,hm,hQ]
      simp only [if_neg hQ,hDraw,hConst,PMF.bind_const]
      rfl
  | setS S =>
    by_cases hS : setAccepts ctx payload S ∧ 0<n
    · simp only [if_pos hS,nativeReplayDraw,hm]
      rw [finiteChallengeCircuits,PMF.map_bind]
      let a : GarbInputArgs := ⟨(ctx.lam,ctx.N,ctx.crs,S),hN⟩
      have hX : ops.inputWord (BeyondDS.tup [encNat ctx.lam,encBin ctx.N,ctx.crs,encSet S]) =
          ppsChallengeInput P H ctx.lam ctx.N ctx.crs S := hInput a
      simp only [hX]
      let run (msg : Str) :=
        (finiteFixedChallengeCircuit P K (ctx.lam,ctx.N,ctx.crs,[],ctx.target,msg)).map
          (fun C => (challengeInputFrame ctx.code r.1 C.code,
            garbInputWord (ppsChallengeInput P H ctx.lam ctx.N ctx.crs S)))
      have hLaw (nonce : Str) (hn : nonce ∈ (AvgPHETH.uniformDist ctx.lam).support) :
          (AvgPHETH.uniformDist left).map (fun tape =>
            (challengeInputFrame ctx.code r.1 (ops.circuit
              (skEncInputCode (ctx.lam,ctx.N,ctx.crs,[],ctx.target,if payload then ctx.message else nonce),tape)),
             garbInputWord (ppsChallengeInput P H ctx.lam ctx.N ctx.crs S))) =
            run (if payload then ctx.message else nonce) := by
        let msg := if payload then ctx.message else nonce
        have good : msg.length=ctx.lam ∨ payload=true ∧ msg=ctx.message := by
          cases h : payload
          · exact Or.inl (by simpa [msg,h] using garbFair_support_length hn)
          · exact Or.inr ⟨rfl,by simp [msg,h]⟩
        change _ = run msg
        rw [show (fun tape => (challengeInputFrame ctx.code r.1 (ops.circuit
              (skEncInputCode (ctx.lam,ctx.N,ctx.crs,[],ctx.target,msg),tape)),
             garbInputWord (ppsChallengeInput P H ctx.lam ctx.N ctx.crs S))) =
          (fun code => (challengeInputFrame ctx.code r.1 code,
            garbInputWord (ppsChallengeInput P H ctx.lam ctx.N ctx.crs S))) ∘
            (fun tape => ops.circuit (skEncInputCode (ctx.lam,ctx.N,ctx.crs,[],ctx.target,msg),tape)) by rfl,
          ← PMF.map_comp,hCircuit ctx.target msg (Or.inr ⟨rfl,good⟩),PMF.map_comp]
        rfl
      rw [key_bind_eq_on_support _ _ _ hLaw]
      cases payload <;> simp [run,PMF.pure_bind,PMF.bind_const] <;> rfl
    · have hDraw (nonce : Str) : nativeReplayDraw ops ctx payload n r nonce = fun _ => garbFinishFair := by
        funext tail
        simp [nativeReplayDraw,hm,hS]
      simp only [if_neg hS,hDraw,hConst,PMF.bind_const]

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PPSLattice.FiniteCoins

def garbBootSeed (N i ell : ℕ) (message state : Str) : Str :=
  BeyondDS.tup [encBin 0,encBin N,encBin i,message,state,encNat ell]

def garbBootFrame (A : RestrictedDec.Adversary) (ctx : GarbReplayContext) (state : Str) : Str :=
  activeFrame ctx.code (fuelWord (A.p.eval ctx.lam)) state
    (BeyondDS.tup [ctx.crs,BeyondDS.tup [ctx.nonce,ctx.mask]])

theorem garbBoot_uniform (P : Params) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (payload : Bool) (budget : Polynomial ℕ) (a : C46Input) (i ell : ℕ) (message state reply : Str)
    (hBoot : (AvgPHETH.uniformDist (budget.eval a.lam)).map (fun tape => ops.boot (a.code,tape)) =
      finiteGarbBootLaw P sC F G a) :
    (AvgPHETH.uniformDist (budget.eval a.lam)).map
      (fun tape => garbReplayStep A ops payload (encNat a.lam,garbBootSeed a.N i ell message state,reply,tape)) =
      (AvgPHETH.uniformDist a.lam).bind fun nonce =>
        (construction46FiniteGSetup P a.lam a.N).bind fun crs =>
          (F.sim1 a.lam (c46L P sC G a.lam a.N) nonce).bind fun eqKey =>
            (AvgPHETH.uniformDist (c46L P sC G a.lam a.N)).map fun mask =>
              (garbBootFrame A ⟨a.lam,a.N,i,message,ell,nonce,crs,eqKey,mask⟩ state,garbQueryWord []) := by
  let parse (packed : Str) :=
    (garbBootFrame A ⟨a.lam,a.N,i,message,ell,fword 0 packed,fword 1 packed,fword 2 packed,
      fword 3 packed⟩ state,garbQueryWord [])
  have he (tape : Str) :
      garbReplayStep A ops payload (encNat a.lam,garbBootSeed a.N i ell message state,reply,tape) =
        parse (ops.boot (a.code,tape)) := by
    have hNE : (garbBootSeed a.N i ell message state).isEmpty = false := by
      cases h : (garbBootSeed a.N i ell message state).isEmpty
      · rfl
      · have h' := List.isEmpty_iff_length_eq_zero.mp h
        simp [garbBootSeed,BeyondDS.tup_length_eq] at h'
    have hLam : ((encNat a.lam).drop 1).length = a.lam := by simp [encNat]
    simp only [garbReplayStep,hNE,Bool.false_eq_true,if_false,garbBootSeed,fword,
      BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,decBin_encBin_checked,if_true,
      garbBootStep,hLam,replayContext]
    rfl
  simp only [he]
  change (AvgPHETH.uniformDist _).map (parse ∘ fun tape => ops.boot (a.code,tape)) = _
  rw [← PMF.map_comp,hBoot]
  simp only [finiteGarbBootLaw,PMF.map_bind,PMF.map_comp,Function.comp_def,parse,
    fword,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ]

private def encodeGuess (r : Str × Str) : Str × Str :=
  match decPMove r.2 with
  | .guess b => ([],garbGuessWord b)
  | _ => ([],garbInputWord [])

private theorem encodeGuess_native (r : Str × Str) :
    encodeGuess r = if ReactiveTape.nativeTag false (fword 0 r.2) ||
          ReactiveTape.nativeTag true (fword 0 r.2) then
      ([],garbInputWord []) else ([],garbGuessWord ((fword 1 r.2).getD 0 false)) := by
  by_cases hF : ReactiveTape.nativeTag false (fword 0 r.2) = true
  · simp [encodeGuess,decPMove_native,hF]
  · have hf := Bool.eq_false_iff.mpr hF
    by_cases hT : ReactiveTape.nativeTag true (fword 0 r.2) = true
    · simp [encodeGuess,decPMove_native,hf,hT]
    · have ht := Bool.eq_false_iff.mpr hT
      simp [encodeGuess,decPMove_native,hf,ht]
      cases fword 1 r.2 <;> rfl

theorem garbReplayFinalActivate (F : SEPRF) (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (payload : Bool) (p : Polynomial ℕ) (ctx : GarbReplayContext) (s xG Ct : Str)
    (hBudget : A.p.eval ctx.lam ≤ p.eval ctx.lam)
    (hWidth : max (garbInputWord []).length (max (garbGuessWord false).length
      (garbGuessWord true).length) ≤ p.eval ctx.lam)
    (hKey : (AvgPHETH.uniformDist (p.eval ctx.lam-A.p.eval ctx.lam)).map (fun tape =>
      ops.equivocate (BeyondDS.tup [ctx.equivKey,xorStr ctx.mask Ct],tape)) =
      F.sim2 ctx.equivKey (xorStr ctx.mask Ct)) :
    (garbReplayAdversary A ops payload p).activate ctx.lam (challengeCircuitFrame ctx.code s xG) Ct =
      garbProtocolFinish F A ctx s xG Ct := by
  have hNative (tape : Str) :
      garbReplayStep A ops payload
        (encNat ctx.lam,challengeCircuitFrame ctx.code s xG,Ct,tape) =
      encodeGuess (reactiveStep A ctx.lam s (BeyondDS.tup [
        ops.equivocate (BeyondDS.tup [ctx.equivKey,xorStr ctx.mask Ct],tape.drop (A.p.eval ctx.lam)),xG]) tape) := by
    have hNE : (challengeCircuitFrame ctx.code s xG).isEmpty = false := by
      cases h : (challengeCircuitFrame ctx.code s xG).isEmpty
      · rfl
      · have h' := List.isEmpty_iff_length_eq_zero.mp h
        simp [challengeCircuitFrame,BeyondDS.tup_length_eq] at h'
    have hLam : ((encNat ctx.lam).drop 1).length = ctx.lam := by simp [encNat]
    simp only [garbReplayStep,hNE,Bool.false_eq_true,if_false,challengeCircuitFrame,fword,
      BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,decBin_encBin_checked,
      show (4:ℕ)≠0 by decide,show (4:ℕ)≠1 by decide,show (4:ℕ)≠2 by decide,show (4:ℕ)≠3 by decide,
      if_true,deliverFinal,GarbReplayContext.code]
    simp only [fword,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,hLam,
      encodeGuess_native]
    rfl
  have hSize (r : Str × Str) : (encodeGuess r).1.length ≤ p.eval ctx.lam ∧
      (encodeGuess r).2.length ≤ p.eval ctx.lam := by
    cases hm : decPMove r.2 with
    | guess b =>
      cases b
      · exact ⟨by simp [encodeGuess,hm],by
          simpa only [encodeGuess,hm] using (le_max_left _ _).trans ((le_max_right _ _).trans hWidth)⟩
      · exact ⟨by simp [encodeGuess,hm],by
          simpa only [encodeGuess,hm] using (le_max_right _ _).trans ((le_max_right _ _).trans hWidth)⟩
    | query i mu =>
      exact ⟨by simp [encodeGuess,hm],by
        simpa only [encodeGuess,hm] using (le_max_left _ _).trans hWidth⟩
    | setS S =>
      exact ⟨by simp [encodeGuess,hm],by
        simpa only [encodeGuess,hm] using (le_max_left _ _).trans hWidth⟩
  rw [garbReplayActivate_of_width _ _ _ _ _ _ _ (fun tape _ => hNative tape ▸ hSize _)]
  simp only [hNative]
  let cap := A.p.eval ctx.lam
  let extra := p.eval ctx.lam - cap
  have hLen : cap+extra=p.eval ctx.lam := by omega
  conv_lhs => rw [← hLen,← uniformDist_bind_append]
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
  simp only [PMF.map]
  rw [PMF.bind_comm]
  let eqv (tape : Str) := ops.equivocate (BeyondDS.tup [ctx.equivKey,xorStr ctx.mask Ct],tape)
  have hAfter (tail : Str) :
      (AvgPHETH.uniformDist cap).map (fun first =>
        encodeGuess (reactiveStep A ctx.lam s (BeyondDS.tup [
          ops.equivocate (BeyondDS.tup [ctx.equivKey,xorStr ctx.mask Ct],(first++tail).drop cap),xG])
          (first++tail))) =
      (A.activate ctx.lam s (BeyondDS.tup [eqv tail,xG])).map encodeGuess := by
    rw [← reactiveStep_uniform A ctx.lam cap s (BeyondDS.tup [eqv tail,xG]) (le_rfl : _ ≤ cap),PMF.map_comp]
    simp only [PMF.map,PMF.bind_bind]
    apply key_bind_eq_on_support
    intro first hFirst
    have hF : first.length = cap := garbFair_support_length hFirst
    simp only [Function.comp_def]
    rw [← hF,List.drop_left]
    have hTake : (first++tail).take (A.p.eval ctx.lam) = first.take (A.p.eval ctx.lam) := by
      rw [show A.p.eval ctx.lam = cap from rfl,← hF,List.take_left,List.take_length]
    simp only [encodeGuess,eqv,reactiveStep,hTake,Function.comp_def]
  change (AvgPHETH.uniformDist extra).bind (fun tail =>
    (AvgPHETH.uniformDist cap).map (fun first =>
      encodeGuess (reactiveStep A ctx.lam s (BeyondDS.tup [
        ops.equivocate (BeyondDS.tup [ctx.equivKey,xorStr ctx.mask Ct],(first++tail).drop cap),xG])
        (first++tail)))) = _
  simp only [hAfter]
  change (AvgPHETH.uniformDist extra).bind
    ((fun key => (A.activate ctx.lam s (BeyondDS.tup [key,xG])).map encodeGuess) ∘ eqv) = _
  rw [← PMF.bind_map]
  change (AvgPHETH.uniformDist extra).map eqv = _ at hKey
  rw [hKey]
  rfl

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3100000

namespace PPSLattice.FiniteCoins

theorem garbReplayActivate_of_law (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (payload : Bool) (p : Polynomial ℕ) (lam : ℕ) (frame reply : Str) (law : PMF (Str × Str))
    (hLaw : (AvgPHETH.uniformDist (p.eval lam)).map
        (fun tape => garbReplayStep A ops payload (encNat lam,frame,reply,tape)) = law)
    (hCap : ∀ r ∈ law.support, r.1.length ≤ p.eval lam ∧ r.2.length ≤ p.eval lam) :
    (garbReplayAdversary A ops payload p).activate lam frame reply = law := by
  rw [garbReplayActivate_of_width A ops payload p lam frame reply]
  · exact hLaw
  · intro tape ht
    apply hCap
    rw [← hLaw]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨tape,ht,rfl⟩

private theorem tup_nonempty (a : Str) (as : List Str) :
    (BeyondDS.tup (a :: as)).isEmpty = false := by
  cases h : (BeyondDS.tup (a::as)).isEmpty
  · rfl
  · have h' := List.isEmpty_iff_length_eq_zero.mp h
    simp [BeyondDS.tup_length_eq] at h'

theorem garbReplayActive_eq (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (ctx : GarbReplayContext) (payload : Bool) (n : ℕ) (s w reply tape : Str) :
    garbReplayStep A ops payload (encNat ctx.lam,activeFrame ctx.code (fuelWord n) s w,reply,tape) =
      garbAction A ops payload (encNat ctx.lam,ctx.code,fuelWord n,s,w,tape) := by
  simp only [garbReplayStep,activeFrame,tup_nonempty,Bool.false_eq_true,if_false,fword,
    BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,decBin_encBin_checked,
    Nat.one_ne_zero,if_true]

theorem garbReplayOrdinary_eq (F : SEPRF) (A : RestrictedDec.Adversary) (ops : GarbReplayOps)
    (ctx : GarbReplayContext) (payload : Bool) (n : ℕ) (s t Ct tape : Str)
    (hPrf : ∀ key nonce, ops.evalPRF (BeyondDS.tup [key,nonce]) = F.eval key nonce) :
    garbReplayStep A ops payload (encNat ctx.lam,ordinaryFrame ctx.code (fuelWord n) s t,Ct,tape) =
      garbAction A ops payload (encNat ctx.lam,ctx.code,fuelWord n,s,replayReply F ctx t Ct,tape) := by
  simp only [garbReplayStep,ordinaryFrame,tup_nonempty,Bool.false_eq_true,if_false,fword,
    BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,decBin_encBin_checked,
    show (2 : ℕ) ≠ 0 by decide,show (2 : ℕ) ≠ 1 by decide,if_true, GarbReplayContext.code,hPrf,replayReply]

theorem garbAction_uniform_zero (P : Params) (K : Str → RestrictedDec.Circuit) (H : HomEval)
    (A : RestrictedDec.Adversary) (ops : GarbReplayOps) (ctx : GarbReplayContext)
    (payload : Bool) (budget : ℕ) (s w : Str) :
    (AvgPHETH.uniformDist budget).map
        (fun tape => garbAction A ops payload (encNat ctx.lam,ctx.code,fuelWord 0,s,w,tape)) =
      garbProtocolAction P K H A ctx payload 0 s w := by
  change _ = PMF.pure garbFinishFair
  simp only [garbAction,fuelWord,List.replicate_zero,List.isEmpty_nil,if_true]
  exact PMF.map_const _ _

/-- Stitch the native active-query, continuation, scheduling and final steps together.
The only size assumptions are support-only bounds and sufficient explicit fair tapes. -/
theorem garbReplay_protocolActivation (P : Params) (K : Str → RestrictedDec.Circuit) (H : HomEval)
    (F : SEPRF) (A : RestrictedDec.Adversary) (ops : GarbReplayOps) (ctx : GarbReplayContext)
    (payload : Bool) (p : Polynomial ℕ) (garbledCap : ℕ)
    (hN : 1 ≤ ctx.N) (hBudget : A.p.eval ctx.lam + ctx.lam ≤ p.eval ctx.lam)
    (hCircuit : ∀ i mu, queryAccepts ctx i mu ∨ (i=ctx.target ∧
        (mu.length=ctx.lam ∨ payload=true ∧ mu=ctx.message)) →
      (AvgPHETH.uniformDist (p.eval ctx.lam-(A.p.eval ctx.lam+ctx.lam))).map
          (fun tape => ops.circuit (skEncInputCode (ctx.lam,ctx.N,ctx.crs,[],i,mu),tape)) =
        (finiteFixedChallengeCircuit P K (ctx.lam,ctx.N,ctx.crs,[],i,mu)).map RestrictedDec.Circuit.code)
    (hInput : ∀ a : GarbInputArgs, ops.inputWord (garbInputCode a) =
        ppsChallengeInput P H a.val.1 a.val.2.1 a.val.2.2.1 a.val.2.2.2)
    (hPrf : ∀ key nonce, ops.evalPRF (BeyondDS.tup [key,nonce]) = F.eval key nonce)
    (hKey : ∀ Ct, (AvgPHETH.uniformDist (p.eval ctx.lam-A.p.eval ctx.lam)).map (fun tape =>
        ops.equivocate (BeyondDS.tup [ctx.equivKey,xorStr ctx.mask Ct],tape)) =
      F.sim2 ctx.equivKey (xorStr ctx.mask Ct))
    (hAct : ∀ fuel, fuel ≤ A.p.eval ctx.lam → ∀ s w, ∀ o ∈ (garbProtocolAction P K H A ctx payload fuel s w).support,
      o.1.length ≤ p.eval ctx.lam ∧ o.2.length ≤ p.eval ctx.lam)
    (hCh : ∀ s, s.length ≤ A.p.eval ctx.lam → ∀ x, x.length ≤ garbledCap →
        ∀ C ∈ (finiteChallengeCircuits P K ctx.lam ctx.N ctx.target ctx.crs
          (if payload then PMF.pure ctx.message else AvgPHETH.uniformDist ctx.lam)).support,
      (challengeCircuitFrame ctx.code s x).length ≤ p.eval ctx.lam ∧ (garbCircuitWord C.code).length ≤ p.eval ctx.lam)
    (hFinal : max (garbInputWord []).length (max (garbGuessWord false).length (garbGuessWord true).length) ≤ p.eval ctx.lam)
    (hDummy : (BeyondDS.tup [encBin 6]).length ≤ p.eval ctx.lam)
    (hDummyWord : (garbCircuitWord dummyFigure.code).length ≤ p.eval ctx.lam) :
    GarbProtocolActivation P K H F A (garbReplayAdversary A ops payload p) ctx payload garbledCap := by
  have hAction (fuel : ℕ) (s input : Str) :
      (AvgPHETH.uniformDist (p.eval ctx.lam)).map
        (fun tape => garbAction A ops payload (encNat ctx.lam,ctx.code,fuelWord fuel,s,input,tape)) =
      garbProtocolAction P K H A ctx payload fuel s input := by
    cases fuel
    · exact garbAction_uniform_zero P K H A ops ctx payload _ s input
    · exact garbAction_uniform P K H A ops ctx payload _ _ s input hN hBudget hCircuit hInput
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro fuel s w reply hFuel
    apply garbReplayActivate_of_law
    · simpa only [garbReplayActive_eq] using hAction fuel s w
    · exact hAct fuel hFuel s w
  · intro fuel s t Ct hFuel
    apply garbReplayActivate_of_law
    · simpa only [garbReplayOrdinary_eq F A ops ctx payload fuel s t Ct _ hPrf] using
        hAction fuel s (replayReply F ctx t Ct)
    · exact hAct fuel hFuel s (replayReply F ctx t Ct)
  · intro s C x hs hx hC
    obtain ⟨h₁,h₂⟩ := hCh s hs x hx C hC
    exact garbReplayChallengeInputActivate A ops payload p ctx.lam ctx.code s x C h₁ h₂
  · intro s x Ct
    exact garbReplayFinalActivate F A ops payload p ctx s x Ct (by omega) hFinal (hKey Ct)
  · intro x
    exact garbReplayDummyInputActivate A ops payload p ctx.lam x hDummy hDummyWord
  · intro Ct
    exact garbReplayDummyFinalActivate A ops payload p ctx.lam Ct
      ((le_max_left _ _).trans ((le_max_right _ _).trans hFinal))

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace PPSLattice.FiniteCoins

def sourceReplayDims (P : Params) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (lam N : ℕ) : Str :=
  BeyondDS.tup [encNat lam,encNat (sC lam N (P.n lam N) (P.q lam N)),
    encNat (c46InLen P lam N),encNat (c46OutLen P lam N)]

def replayReqN (r : Str × Str) : ℕ := decBin (fword 0 r.2)
def replayReqI (r : Str × Str) : ℕ := decBin (fword 1 r.2)
def replayReqMsg (r : Str × Str) : Str := fword 2 r.2

def validReplayRequest (payload : Bool) (lam : ℕ) (r : Str × Str) : Prop :=
  replayReqI r ∈ Finset.Icc 1 (replayReqN r) ∧ (payload=true → (replayReqMsg r).length=lam)

private theorem replay_widths_pos (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (lam N : ℕ) (hLam : 1 ≤ lam) (hN : 1 ≤ N) :
    1 ≤ sC lam N (P.n lam N) (P.q lam N) ∧ 1 ≤ c46InLen P lam N := by
  obtain ⟨hq,hn,_⟩ := hP.1 lam N hN
  refine ⟨figCompilerValid_size_pos K sC hK lam N (P.n lam N) (P.q lam N) hLam hN hq,?_⟩
  have hp : 0 < Nat.clog 2 (P.q lam N) := Nat.clog_pos (by decide) hq.one_lt
  unfold c46InLen Params.m
  exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hp)) hp

theorem finiteGsetup_canonical (P : Params) (lam N : ℕ) (hN : 1 ≤ N) (crs : Str)
    (hCrs : crs ∈ (construction46FiniteGSetup P lam N).support) :
    ∃ M : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N * P.m lam N)) (ZMod (P.q lam N)),
      crs=encMat (P.q lam N) M := by
  rw [construction46FiniteGSetup_positive_law P lam N hN] at hCrs
  obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hCrs
  exact ⟨a,rfl⟩

/-- The start and boot activations and the interior protocol yield one exact
external garbling adversary simulation. -/
theorem fullFiniteGarbReplay (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (G : Garb) (A D : RestrictedDec.Adversary)
    (payload : Bool) (lam : ℕ) (hLam : 1 ≤ lam)
    (hSpare : A.p.eval lam+5 ≤ D.p.eval lam)
    (hStart : D.activate lam [] (BeyondDS.tup []) =
      (A.activate lam [] (BeyondDS.tup [])).map (semanticGarbStart (sourceReplayDims P sC lam) lam payload))
    (hBoot : ∀ r ∈ (A.activate lam [] (BeyondDS.tup [])).support,
      validReplayRequest payload lam r →
      let N := replayReqN r
      let i := replayReqI r
      let message := replayReqMsg r
      let ell := c46InLen P lam N
      let L := c46L P sC G lam N
      D.activate lam (garbBootSeed N i ell message r.1) (encNat lam) =
        (AvgPHETH.uniformDist lam).bind fun nonce =>
        (construction46FiniteGSetup P lam N).bind fun crs =>
        (F.sim1 lam L nonce).bind fun eqKey =>
        (AvgPHETH.uniformDist L).map fun mask =>
          (garbBootFrame A ⟨lam,N,i,message,ell,nonce,crs,eqKey,mask⟩ r.1,garbQueryWord []))
    (hInterior : ∀ r ∈ (A.activate lam [] (BeyondDS.tup [])).support,
      validReplayRequest payload lam r →
      let N := replayReqN r
      let i := replayReqI r
      let message := replayReqMsg r
      let ell := c46InLen P lam N
      let size := sC lam N (P.n lam N) (P.q lam N)
      let L := c46L P sC G lam N
      ∀ gk ∈ (G.setup lam size ell).support, ∀ nonce ∈ (AvgPHETH.uniformDist lam).support,
      ∀ crs ∈ (construction46FiniteGSetup P lam N).support,
      ∀ eqKey ∈ (F.sim1 lam L nonce).support, ∀ mask ∈ (AvgPHETH.uniformDist L).support,
      let ctx : GarbReplayContext := ⟨lam,N,i,message,ell,nonce,crs,eqKey,mask⟩
      ∃ cap, GarbProtocolActivation P K H F A D ctx payload cap ∧
        ∀ S, (G.inpGarb gk (ppsChallengeInput P H lam N crs S)).length ≤ cap)
    (simulated : Bool) :
    garbGuess G D lam simulated = finitePpsHybrid34 P K sC H F G payload simulated A lam := by
  classical
  unfold garbGuess
  rw [hStart,PMF.bind_map]
  unfold finitePpsHybrid34
  apply key_bind_eq_on_support
  intro r hr
  let N := replayReqN r
  let i := replayReqI r
  let msg := replayReqMsg r
  let ell := c46InLen P lam N
  let sz := sC lam N (P.n lam N) (P.q lam N)
  let L := c46L P sC G lam N
  by_cases hReq : validReplayRequest payload lam r
  · have hi := hReq.1
    have hMu := hReq.2
    have hN : 1 ≤ N := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
    have hPos := replay_widths_pos P c hP K sC hK lam N hLam hN
    have hInit : semanticGarbStart (sourceReplayDims P sC lam) lam payload r =
        (garbBootSeed N i ell msg r.1,BeyondDS.tup [encNat sz,encNat ell]) := by
      have hp : decBin (fword 1 r.2) ∈ Finset.Icc 1 (decBin (fword 0 r.2)) ∧
        (payload=true → (fword 2 r.2).length=lam) := hReq
      unfold semanticGarbStart
      dsimp only
      rw [if_pos hp]
      simp only [sourceReplayDims,fword,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ]
      rfl
    change _ = if i ∈ Finset.Icc 1 N ∧ (payload=true → msg.length=lam) then _ else _
    have hPos' : 1 ≤ sz ∧ 1 ≤ ell := hPos
    have hGood : i ∈ Finset.Icc 1 N ∧ (payload=true → msg.length=lam) := hReq
    simp only [Function.comp_def,hInit,BeyondDS.untup_tup_checked,List.getD_cons_zero,
      List.getD_cons_succ,BeyondDS.decNat_encNat_checked,if_pos hPos',if_pos hGood]
    have hBootEq : D.activate lam (garbBootSeed N i ell msg r.1) (encNat lam) =
        (AvgPHETH.uniformDist lam).bind fun nonce =>
        (construction46FiniteGSetup P lam N).bind fun crs =>
        (F.sim1 lam L nonce).bind fun eqKey =>
        (AvgPHETH.uniformDist L).map fun mask =>
          (garbBootFrame A ⟨lam,N,i,msg,ell,nonce,crs,eqKey,mask⟩ r.1,garbQueryWord []) :=
      hBoot r hr hReq
    have he : D.p.eval lam = (A.p.eval lam + (D.p.eval lam-1-A.p.eval lam))+1 := by omega
    rw [he]
    simp only [garbRun,hBootEq,PMF.bind_bind,finiteConstruction46]
    rw [PMF.bind_comm]
    apply key_bind_eq_on_support
    intro nonce hNonce
    rw [PMF.bind_comm]
    apply key_bind_eq_on_support
    intro crs hCrs
    apply key_bind_eq_on_support
    intro gk hGk
    apply key_bind_eq_on_support
    intro key hKey
    rw [PMF.bind_map]
    apply key_bind_eq_on_support
    intro mask hMask
    obtain ⟨cap,hAct,hCap⟩ := hInterior r hr hReq gk hGk nonce hNonce crs hCrs key hKey mask hMask
    obtain ⟨A₀,hA₀⟩ := finiteGsetup_canonical P lam N hN crs hCrs
    let ctx : GarbReplayContext := ⟨lam,N,i,msg,ell,nonce,crs,key,mask⟩
    let response := BeyondDS.tup [crs,BeyondDS.tup [nonce,mask]]
    let spare := D.p.eval lam-1-A.p.eval lam
    have hSpare' : 4 ≤ spare := by omega
    have h := garbProtocol_middle_eq P c hP K sC hK H F G A D ctx payload simulated gk cap hAct hCap
      rfl hi hMu A₀ hA₀ (A.p.eval lam) spare hSpare' le_rfl r.1 response
      (garbBootFrame A ctx r.1) [] (hAct.active _ _ _ _ le_rfl)
    simpa only [Function.comp_def,garbEmptyQuery_eq,ctx,response,spare,sz,N,i,msg,
      replayReqN,replayReqI,replayReqMsg,fword,finiteConstruction46] using h
  · have hInit : semanticGarbStart (sourceReplayDims P sC lam) lam payload r = ([],[]) := by
      unfold validReplayRequest replayReqI replayReqN replayReqMsg at hReq
      simp only [semanticGarbStart,if_neg hReq]
    unfold validReplayRequest replayReqI replayReqN replayReqMsg fword at hReq
    simp only [Function.comp_def,hInit,if_neg hReq]
    rfl

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3700000

namespace PPSLattice.FiniteCoins

theorem replay_adversary_outputs_bounded (A : RestrictedDec.Adversary) (lam : ℕ) (s w : Str)
    (r : Str × Str) (hr : r ∈ (A.activate lam s w).support) :
    r.1.length ≤ A.p.eval lam ∧ r.2.length ≤ A.p.eval lam := by
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨List.length_take_le _ _,List.length_take_le _ _⟩

theorem replay_encBin_mono {a b : ℕ} (h : a ≤ b) : (encBin a).length ≤ (encBin b).length := by
  simpa only [encBin,← Nat.size_eq_bits_len] using Nat.size_le_size h

theorem replay_encBin_canonical_length (word : Str) : (encBin (decBin word)).length ≤ word.length := by
  simpa only [encBin,Nat.size_eq_bits_len] using (Nat.size_le.mpr (decBin_lt_pow word))

theorem replay_tup_field_length {fields : List Str} {w : Str} (h : w ∈ fields) :
    w.length ≤ (BeyondDS.tup fields).length := by
  have hs : w.length ≤ (fields.map List.length).sum := by
    induction fields with
    | nil => simp at h
    | cons a as ih =>
      simp only [List.mem_cons] at h
      simp only [List.map_cons,List.sum_cons]
      rcases h with rfl|hw
      · omega
      · have hi := ih hw
        omega
  rw [BeyondDS.tup_length_eq]
  omega

theorem replay_tup_length_le (fields : List Str) (cap : ℕ)
    (hSize : ∀ w ∈ fields, w.length ≤ cap) :
    (BeyondDS.tup fields).length ≤ 2*fields.length*(cap+1) := by
  rw [BeyondDS.tup_length_eq]
  have hSum : (fields.map List.length).sum ≤ fields.length*cap := by
    induction fields with
    | nil => simp
    | cons a as ih =>
      have he := hSize a (List.mem_cons_self ..)
      have ht := ih (fun w hw => hSize w (List.mem_cons_of_mem a hw))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,one_mul]
      omega
  calc
    _ ≤ 2*(fields.length*cap+fields.length) := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hSum _)
    _ = 2*fields.length*(cap+1) := by ring

theorem replay_boot_member (P : Params) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (F : SEPRF) (G : Garb)
    (a : C46Input) (nonce crs key mask : Str)
    (hn : nonce ∈ (AvgPHETH.uniformDist a.lam).support)
    (hr : crs ∈ (construction46FiniteGSetup P a.lam a.N).support)
    (hk : key ∈ (F.sim1 a.lam (c46L P sC G a.lam a.N) nonce).support)
    (hm : mask ∈ (AvgPHETH.uniformDist (c46L P sC G a.lam a.N)).support) :
    BeyondDS.tup [nonce,crs,key,mask] ∈ (finiteGarbBootLaw P sC F G a).support := by
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨nonce,hn,(PMF.mem_support_bind_iff _ _ _).2
    ⟨crs,hr,(PMF.mem_support_bind_iff _ _ _).2 ⟨key,hk,(PMF.mem_support_map_iff _ _ _).2 ⟨mask,hm,rfl⟩⟩⟩⟩

/-- Polynomial envelopes for all lengths and native coin requests seen in one valid
external-garbling replay, uniformly in the selected population. -/
structure GarbResourceEnvelope (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (pBoot pCir pSim env : Polynomial ℕ) : Prop where
  base (lam : ℕ) : lam+1 ≤ env.eval lam ∧ A.p.eval lam ≤ env.eval lam ∧ 1 ≤ env.eval lam
  dimensions (a : C46Input) (hN : (encBin a.N).length ≤ A.p.eval a.lam) :
    (encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N))).length ≤ env.eval a.lam ∧
      (encNat (c46InLen P a.lam a.N)).length ≤ env.eval a.lam ∧ c46L P sC G a.lam a.N ≤ env.eval a.lam
  boot (a : C46Input) (hN : (encBin a.N).length ≤ A.p.eval a.lam) :
    pBoot.eval a.code.length ≤ env.eval a.lam ∧ ∀ w ∈ (finiteGarbBootLaw P sC F G a).support, w.length ≤ env.eval a.lam
  circuit (a : C46Input) (hN : (encBin a.N).length ≤ A.p.eval a.lam)
      (crs : Str) (hCrs : crs ∈ (construction46FiniteGSetup P a.lam a.N).support)
      (i : ℕ) (hi : i ≤ a.N) (mu : Str) (hm : mu.length ≤ max a.lam (A.p.eval a.lam)) :
    pCir.eval (skEncInputCode (a.lam,a.N,crs,[],i,mu)).length ≤ env.eval a.lam ∧
      ∀ C ∈ (finiteFixedChallengeCircuit P K (a.lam,a.N,crs,[],i,mu)).support, C.code.length ≤ env.eval a.lam
  equiv (a : C46Input) (hN : (encBin a.N).length ≤ A.p.eval a.lam) (nonce eqKey mask : Str)
      (hNonce : nonce ∈ (AvgPHETH.uniformDist a.lam).support)
      (hKey : eqKey ∈ (F.sim1 a.lam (c46L P sC G a.lam a.N) nonce).support)
      (hMask : mask ∈ (AvgPHETH.uniformDist (c46L P sC G a.lam a.N)).support) :
    ∀ Ct, pSim.eval (BeyondDS.tup [eqKey,xorStr mask Ct]).length ≤ env.eval a.lam
  garbledInput (a : C46Input) (hN : (encBin a.N).length ≤ A.p.eval a.lam) (gk : Str)
      (hg : gk ∈ (G.setup a.lam (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N))
        (c46InLen P a.lam a.N)).support) (crs : Str) (S : Finset ℕ) :
    (G.inpGarb gk (ppsChallengeInput P H a.lam a.N crs S)).length ≤ env.eval a.lam

theorem garbResourceEnvelope (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (hF : F.Efficient) (G : Garb) (hGE : G.Efficient) (hG : G.IsBlindGarb)
    (A : RestrictedDec.Adversary) (pBoot pCir pSim : Polynomial ℕ) :
    ∃ e, GarbResourceEnvelope P K sC H F G A pBoot pCir pSim e := by
  let base : Polynomial ℕ := X+A.p+10
  let request : Polynomial ℕ := 8*base
  have b0 (lam : ℕ) : lam+1 ≤ base.eval lam ∧ A.p.eval lam ≤ base.eval lam ∧ 1 ≤ base.eval lam := by
    simp only [base,eval_add,eval_X,eval_ofNat]
    omega
  have hReq (a : C46Input) (h : (encBin a.N).length ≤ A.p.eval a.lam) : a.code.length ≤ request.eval a.lam := by
    refine (replay_tup_length_le _ (base.eval a.lam) ?_).trans ?_
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · simpa [encNat] using (b0 a.lam).1
      · exact h.trans (b0 a.lam).2.1
    · simp only [request,eval_mul,eval_ofNat,List.length_cons,List.length_nil]
      have := (b0 a.lam).2.2
      omega
  obtain ⟨pD,hD⟩ := (construction46_dimension_codes_poly P c hP K sC hK).garbReplayEncodedOutputLength
  have hpL := construction46_garbled_length_poly P c hP K sC hK G hGE hG
  obtain ⟨pL,hL⟩ := hpL.garbReplayEncodedOutputLength
  obtain ⟨pB,hB⟩ := (garbBoot_ppt P c hP sC F hF G hpL).outputLength_le_polynomial
  obtain ⟨pC,hC⟩ := (finiteFixedChallengeCircuit_ppt P c hP K sC hK).outputLength_le_polynomial
  obtain ⟨pG,hGlen⟩ := hGE.1.outputLength_le_polynomial
  obtain ⟨pIn,hIn⟩ := hGE.2.1.garbReplayEncodedOutputLength
  let core := base+(pD+pL+pBoot+pB).comp request
  let cReq := 24*core
  let gKey := pG.comp (12*core)
  let gInp := pIn.comp (8*(core+gKey))
  let e := core + (pCir+pC).comp cReq + pSim.comp (8*core) + gInp
  have bCore (lam : ℕ) :
      base.eval lam ≤ core.eval lam ∧ pD.eval (request.eval lam) ≤ core.eval lam ∧
      pL.eval (request.eval lam) ≤ core.eval lam ∧
      pBoot.eval (request.eval lam) ≤ core.eval lam ∧ pB.eval (request.eval lam) ≤ core.eval lam := by
    simp only [core,eval_add,eval_comp]
    omega
  have bEnv (lam : ℕ) :
      core.eval lam ≤ e.eval lam ∧ pCir.eval (cReq.eval lam) ≤ e.eval lam ∧
      pC.eval (cReq.eval lam) ≤ e.eval lam ∧ pSim.eval ((8*core).eval lam) ≤ e.eval lam ∧ gInp.eval lam ≤ e.eval lam := by
    simp only [e,eval_add,eval_comp]
    omega
  have dim (a : C46Input) (ha : (encBin a.N).length ≤ A.p.eval a.lam) :
      (encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N))).length ≤ core.eval a.lam ∧
      (encNat (c46InLen P a.lam a.N)).length ≤ core.eval a.lam ∧ c46L P sC G a.lam a.N ≤ core.eval a.lam := by
    have h := (hD a).trans ((eval_mono_nat pD (hReq a ha)).trans (bCore a.lam).2.1)
    have d1 := replay_tup_field_length (fields := [encNat a.lam,encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N)),
      encNat (c46InLen P a.lam a.N),encNat (c46OutLen P a.lam a.N)])
      (w := encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N))) (by simp)
    have d2 := replay_tup_field_length (fields := [encNat a.lam,encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N)),
      encNat (c46InLen P a.lam a.N),encNat (c46OutLen P a.lam a.N)])
      (w := encNat (c46InLen P a.lam a.N)) (by simp)
    have hl' := (hL a).trans ((eval_mono_nat pL (hReq a ha)).trans (bCore a.lam).2.2.1)
    exact ⟨d1.trans h,d2.trans h,(by simp [encNat] : c46L P sC G a.lam a.N ≤ _).trans hl'⟩
  have bootWidth (a : C46Input) (ha : (encBin a.N).length ≤ A.p.eval a.lam) :
      ∀ w ∈ (finiteGarbBootLaw P sC F G a).support, w.length ≤ core.eval a.lam :=
    fun w hw => (hB a w hw).trans ((eval_mono_nat pB (hReq a ha)).trans (bCore a.lam).2.2.2.2)
  have crsCore (a : C46Input) (ha : (encBin a.N).length ≤ A.p.eval a.lam)
      (crs : Str) (hr : crs ∈ (construction46FiniteGSetup P a.lam a.N).support) :
      crs.length ≤ core.eval a.lam := by
    obtain ⟨nonce,hn⟩ := (AvgPHETH.uniformDist a.lam).support_nonempty
    obtain ⟨key,hk⟩ := (F.sim1 a.lam (c46L P sC G a.lam a.N) nonce).support_nonempty
    obtain ⟨mask,hm⟩ := (AvgPHETH.uniformDist (c46L P sC G a.lam a.N)).support_nonempty
    exact (replay_tup_field_length (fields := [nonce,crs,key,mask]) (w:=crs) (by simp)).trans
      (bootWidth a ha _ (replay_boot_member P sC F G a nonce crs key mask hn hr hk hm))
  refine ⟨e,?_⟩
  constructor
  · intro lam
    obtain ⟨x,y,z⟩ := b0 lam
    have hb := (bCore lam).1.trans (bEnv lam).1
    exact ⟨x.trans hb,y.trans hb,z.trans hb⟩
  · intro a ha
    obtain ⟨x,y,z⟩ := dim a ha
    have hb := (bEnv a.lam).1
    exact ⟨x.trans hb,y.trans hb,z.trans hb⟩
  · intro a ha
    refine ⟨(eval_mono_nat pBoot (hReq a ha)).trans ((bCore a.lam).2.2.2.1.trans (bEnv a.lam).1),?_⟩
    exact fun w hw => (bootWidth a ha w hw).trans (bEnv a.lam).1
  · intro a ha crs hCr i hi mu hm
    have hBase := (bCore a.lam).1
    have hLam := (b0 a.lam).1.trans hBase
    have hOne := (b0 a.lam).2.2.trans hBase
    have hI := (replay_encBin_mono hi).trans (ha.trans ((b0 a.lam).2.1.trans hBase))
    have hM : mu.length ≤ core.eval a.lam := hm.trans (max_le (by omega) ((b0 a.lam).2.1.trans hBase))
    have hcode : (skEncInputCode (a.lam,a.N,crs,[],i,mu)).length ≤ cReq.eval a.lam := by
      unfold skEncInputCode
      refine (replay_tup_length_le _ (core.eval a.lam) ?_).trans ?_
      · intro w hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
        · simpa [encNat] using hLam
        · exact ha.trans ((b0 a.lam).2.1.trans hBase)
        · exact crsCore a ha _ hCr
        · exact Nat.zero_le _
        · exact hI
        · exact hM
      · simp only [cReq,eval_mul,eval_ofNat,List.length_cons,List.length_nil]
        omega
    refine ⟨(eval_mono_nat pCir hcode).trans (bEnv a.lam).2.1,?_⟩
    intro C hCirc
    apply (hC _ C.code ((PMF.mem_support_map_iff _ _ _).2 ⟨C,hCirc,rfl⟩)).trans
    exact (eval_mono_nat pC hcode).trans (bEnv a.lam).2.2.1
  · intro a ha nonce key mask hn hk hm Ct
    obtain ⟨crs,hcrs⟩ := (construction46FiniteGSetup P a.lam a.N).support_nonempty
    have hCore := bootWidth a ha _ (replay_boot_member P sC F G a nonce crs key mask hn hcrs hk hm)
    have hKey := (replay_tup_field_length (fields := [nonce,crs,key,mask]) (w:=key) (by simp)).trans hCore
    have hMask := (replay_tup_field_length (fields := [nonce,crs,key,mask]) (w:=mask) (by simp)).trans hCore
    have hXor : (xorStr mask Ct).length ≤ core.eval a.lam := by
      unfold xorStr
      rw [List.length_zipWith]
      exact (min_le_left _ _).trans hMask
    have hCode : (BeyondDS.tup [key,xorStr mask Ct]).length ≤ (8*core).eval a.lam := by
      refine (replay_tup_length_le _ (core.eval a.lam) ?_).trans ?_
      · intro w hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl
        · exact hKey
        · exact hXor
      · simp only [eval_mul,eval_ofNat,List.length_cons,List.length_nil]
        have h := (b0 a.lam).2.2.trans (bCore a.lam).1
        omega
    exact (eval_mono_nat pSim hCode).trans (bEnv a.lam).2.2.2.1
  · intro a ha gk hg crs S
    obtain ⟨hd1,hd2,_⟩ := dim a ha
    have hBase := (bCore a.lam).1
    have hLam := (b0 a.lam).1.trans hBase
    have hOne := (b0 a.lam).2.2.trans hBase
    have hSetup : (BeyondDS.tup [encNat a.lam,encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N)),
        encNat (c46InLen P a.lam a.N)]).length ≤ (12*core).eval a.lam := by
      refine (replay_tup_length_le _ (core.eval a.lam) ?_).trans ?_
      · intro w hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl
        · simpa [encNat] using hLam
        · exact hd1
        · exact hd2
      · simp only [eval_mul,eval_ofNat,List.length_cons,List.length_nil]
        omega
    have hGk : gk.length ≤ gKey.eval a.lam := by
      dsimp only [gKey]
      rw [eval_comp]
      exact (hGlen (a.lam,sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N),
        c46InLen P a.lam a.N) gk hg).trans (eval_mono_nat pG hSetup)
    let x := ppsChallengeInput P H a.lam a.N crs S
    have hx : x.length ≤ core.eval a.lam := by
      change (ppsChallengeInput P H a.lam a.N crs S).length ≤ _
      rw [exactGarbChallengeWidth]
      exact (Nat.le_succ _).trans (by simpa [encNat] using hd2)
    have hInp : (BeyondDS.tup [gk,x]).length ≤ (8*(core+gKey)).eval a.lam := by
      refine (replay_tup_length_le _ ((core+gKey).eval a.lam) ?_).trans ?_
      · intro w hw
        simp only [List.mem_cons,List.not_mem_nil,or_false,eval_add] at hw ⊢
        rcases hw with rfl|rfl <;> omega
      · simp only [eval_mul,eval_ofNat,eval_add,List.length_cons,List.length_nil]
        omega
    exact (hIn (gk,x)).trans ((eval_mono_nat pIn hInp).trans (by
      simpa only [gInp,eval_comp] using (bEnv a.lam).2.2.2.2))

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3700000

namespace PPSLattice.FiniteCoins

private theorem action_width_fair (B : ℕ) (hB : 1 ≤ B) :
    garbFinishFair.1.length ≤ 200*B+200 ∧ garbFinishFair.2.length ≤ 200*B+200 := by
  have h : garbFinishFair.2.length ≤ 200 := by decide
  refine ⟨Nat.zero_le _,?_⟩
  omega

theorem garbProtocolAction_width (P : Params) (K : Str → RestrictedDec.Circuit) (H : HomEval)
    (A : RestrictedDec.Adversary) (ctx : GarbReplayContext) (payload : Bool) (B : ℕ)
    (hB : 1 ≤ B) (hLam : ctx.lam ≤ B) (hA : A.p.eval ctx.lam ≤ B)
    (hEll : c46InLen P ctx.lam ctx.N ≤ B) (hEllNat : ctx.ell ≤ B) (hCtx : ctx.code.length ≤ 32*B)
    (hWidth : ∀ i msg, (queryAccepts ctx i msg ∨ (i=ctx.target ∧
      (msg.length=ctx.lam ∨ (payload=true ∧ msg=ctx.message)))) →
      ∀ C ∈ (finiteFixedChallengeCircuit P K (ctx.lam,ctx.N,ctx.crs,[],i,msg)).support, C.code.length ≤ B)
    (fuel : ℕ) (hFuel : fuel ≤ A.p.eval ctx.lam) (s w : Str) (o : Str × Str)
    (ho : o ∈ (garbProtocolAction P K H A ctx payload fuel s w).support) :
    o.1.length ≤ 200*B+200 ∧ o.2.length ≤ 200*B+200 := by
  classical
  have ze : (garbQueryWord []).length ≤ 200 := by decide
  have stateWord (n : ℕ) (state : Str) (hn : n ≤ B) (hs : state.length ≤ B) :
      (activeFrame ctx.code (fuelWord n) state []).length ≤ 200*B+200 := by
    rw [activeFrame,BeyondDS.tup_length_eq]
    have hPhase : (encBin 1).length ≤ 4 := by decide
    simp only [fuelWord,List.length_replicate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,add_zero]
    omega
  cases fuel with
  | zero =>
    have he : o = garbFinishFair := (PMF.mem_support_pure_iff _ _).mp ho
    subst o
    exact action_width_fair B hB
  | succ n =>
    obtain ⟨r,hr,h⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    have hR := (replay_adversary_outputs_bounded A ctx.lam s w r hr).1.trans hA
    have hn : n ≤ B := (Nat.le_succ n).trans (hFuel.trans hA)
    cases hm : decPMove r.2 with
    | guess guess =>
      have he : o=garbFinishFair := by simpa only [hm,PMF.mem_support_pure_iff] using h
      subst o
      exact action_width_fair B hB
    | query i msg =>
      by_cases hQuery : queryAccepts ctx i msg
      · simp only [hm,if_pos hQuery] at h
        obtain ⟨nonce,hNonce,ht⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
        have hLen := garbFair_support_length hNonce
        by_cases hHit : nonce = ctx.nonce
        · simp only [if_pos hHit,PMF.mem_support_pure_iff] at ht
          subst o
          have hPhase : (encBin 5).length ≤ 4 := by decide
          unfold demoRequest garbInputWord
          simp only [BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            List.length_cons,List.length_nil,add_zero,List.length_map,encNat,List.length_drop,List.length_append,
            List.length_replicate]
          constructor <;> omega
        · simp only [if_neg hHit] at ht
          obtain ⟨C,hC,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
          have hc := hWidth i msg (Or.inl hQuery) C hC
          have hPhase : (encBin 2).length ≤ 4 := by decide
          unfold ordinaryFrame garbQueryWord
          simp only [BeyondDS.tup_length_eq,fuelWord,List.length_replicate,List.map_cons,List.map_nil,List.sum_cons,
            List.sum_nil,List.length_cons,List.length_nil,add_zero]
          constructor <;> omega
      · have he : o = (activeFrame ctx.code (fuelWord n) r.1 [],garbQueryWord []) := by
          simpa only [hm,if_neg hQuery,PMF.mem_support_pure_iff] using h
        subst o
        exact ⟨stateWord n r.1 hn hR,ze.trans (by omega)⟩
    | setS S =>
      by_cases hS : setAccepts ctx payload S ∧ 0<n
      · simp only [hm,if_pos hS] at h
        obtain ⟨C,hC,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
        obtain ⟨msg,hMsg,hCirc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hC
        have hm' : msg.length=ctx.lam ∨ payload=true ∧ msg=ctx.message := by
          cases hPayload : payload
          · exact Or.inl (garbFair_support_length (by simpa only [hPayload,Bool.false_eq_true,if_false] using hMsg))
          · exact Or.inr ⟨rfl,by simpa only [hPayload,if_true,PMF.mem_support_pure_iff] using hMsg⟩
        have hc := hWidth ctx.target msg (Or.inr ⟨rfl,hm'⟩) C hCirc
        have hX : (ppsChallengeInput P H ctx.lam ctx.N ctx.crs S).length ≤ B :=
          (exactGarbChallengeWidth P H ctx.lam ctx.N ctx.crs S).le.trans
            hEll
        have hPhase : (encBin 3).length ≤ 4 := by decide
        unfold challengeInputFrame garbInputWord
        simp only [BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          List.length_cons,List.length_nil,add_zero]
        constructor <;> omega
      · have he : o=garbFinishFair := by simpa only [hm,if_neg hS,PMF.mem_support_pure_iff] using h
        subst o
        exact action_width_fair B hB

theorem garbChallengeFrame_width (A : RestrictedDec.Adversary) (ctx : GarbReplayContext)
    (B : ℕ) (hA : A.p.eval ctx.lam ≤ B) (hCtx : ctx.code.length ≤ 32*B)
    (s : Str) (hs : s.length ≤ A.p.eval ctx.lam) (x : Str) (hx : x.length ≤ B)
    (C : RestrictedDec.Circuit) (hC : C.code.length ≤ B) :
    (challengeCircuitFrame ctx.code s x).length ≤ 200*B+200 ∧
      (garbCircuitWord C.code).length ≤ 200*B+200 := by
  have hPhase : (encBin 4).length ≤ 4 := by decide
  unfold challengeCircuitFrame garbCircuitWord
  simp only [BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,add_zero]
  constructor <;> omega

end PPSLattice.FiniteCoins


open QAlgorithms.Complexity Polynomial
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000

namespace PPSLattice.FiniteCoins

private theorem start_fields_bounded (A : RestrictedDec.Adversary) (lam : ℕ) (r : Str × Str)
    (hr : r ∈ (A.activate lam [] (BeyondDS.tup [])).support) :
    (encBin (replayReqN r)).length ≤ A.p.eval lam ∧
      (encBin (replayReqI r)).length ≤ A.p.eval lam ∧
      (replayReqMsg r).length ≤ A.p.eval lam ∧ r.1.length ≤ A.p.eval lam := by
  have h := replay_adversary_outputs_bounded A lam [] (BeyondDS.tup []) r hr
  have hF (j : ℕ) : (fword j r.2).length ≤ A.p.eval lam :=
    (BeyondDS.untup_field_length_le r.2 j).trans h.2
  exact ⟨(replay_encBin_canonical_length _).trans (hF 0),(replay_encBin_canonical_length _).trans (hF 1),hF 2,h.1⟩

private theorem boot_parsed_width (A : RestrictedDec.Adversary) (ctx : GarbReplayContext) (s : Str) (B : ℕ)
    (hCtx : ctx.code.length ≤ 32*B) (hA : A.p.eval ctx.lam ≤ B)
    (hS : s.length ≤ B) (hCr : ctx.crs.length ≤ B) (hT : ctx.nonce.length ≤ B) (hM : ctx.mask.length ≤ B) :
    (garbBootFrame A ctx s).length ≤ 200*B+200 ∧ (garbQueryWord []).length ≤ 200*B+200 := by
  have cnt : (encBin 1).length ≤ 2 := by decide
  have queryWidth : (garbQueryWord []).length ≤ 200 := by decide
  unfold garbBootFrame activeFrame fuelWord
  simp only [BeyondDS.tup_length_eq,List.length_replicate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,add_zero]
  constructor <;> omega

private theorem context_width (ctx : GarbReplayContext) (B : ℕ) (hB : 1 ≤ B)
    (hN : (encBin ctx.N).length ≤ B) (hI : (encBin ctx.target).length ≤ B)
    (hMu : ctx.message.length ≤ B) (hEll : (encNat ctx.ell).length ≤ B)
    (hPacked : (BeyondDS.tup [ctx.nonce,ctx.crs,ctx.equivKey,ctx.mask]).length ≤ B) :
    ctx.code.length ≤ 32*B := by
  unfold GarbReplayContext.code
  refine (replay_tup_length_le _ B ?_).trans ?_
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hN
    · exact hI
    · exact hMu
    · exact hEll
    all_goals exact (replay_tup_field_length (fields := [ctx.nonce,ctx.crs,ctx.equivKey,ctx.mask]) (by simp)).trans hPacked
  · simp only [List.length_cons,List.length_nil]
    omega

/-- A single native polynomial-time adversary exactly realizes both finite garbling
hybrids at every positive security parameter. It only accesses the garbling oracle. -/
theorem actualGarbReplay_equivalence (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (hF : F.Efficient) (G : Garb)
    (hGE : G.Efficient) (hG : G.IsBlindGarb) (A : RestrictedDec.Adversary) (hA : A.Valid) (payload : Bool) :
    ∃ D : RestrictedDec.Adversary, D.Valid ∧ ∀ lam ≥ 1, ∀ simulated : Bool,
      garbGuess G D lam simulated = finitePpsHybrid34 P K sC H F G payload simulated A lam := by
  obtain ⟨o,pBoot,pCir,pSim,hOps,hDims,hBoot,hCir,hInput,hSim,hPrf⟩ :=
    actualGarbReplayOps P c hP K sC hK H hH F hF G hGE hG
  obtain ⟨e,hE⟩ := garbResourceEnvelope P c hP K sC hK H F hF G hGE hG A pBoot pCir pSim
  let p : Polynomial ℕ := 200*e+200
  let D := garbReplayAdversary A o payload p
  refine ⟨D,garbReplayAdversary_valid A hA o hOps payload p,?_⟩
  intro lam hLam simulated
  let B := e.eval lam
  have hp : p.eval lam = 200*B+200 := by simp [p,B,eval_add,eval_mul]
  obtain ⟨hLamB,hAB,hB⟩ := hE.base lam
  change lam+1 ≤ B at hLamB
  change A.p.eval lam ≤ B at hAB
  change 1 ≤ B at hB
  have hSpare : A.p.eval lam+5 ≤ p.eval lam := by omega
  have hStartWidth :
      ∀ x ∈ ((A.activate lam [] (BeyondDS.tup [])).map
        (semanticGarbStart (sourceReplayDims P sC lam) lam payload)).support,
        x.1.length ≤ p.eval lam ∧ x.2.length ≤ p.eval lam := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    by_cases h : validReplayRequest payload lam r
    · obtain ⟨hrN,hrI,hrMsg,hrState⟩ := start_fields_bounded A lam r hr
      have hN : 1 ≤ replayReqN r := (Finset.mem_Icc.mp h.1).1.trans (Finset.mem_Icc.mp h.1).2
      let a : C46Input := ⟨lam,replayReqN r,hLam,hN⟩
      obtain ⟨hdS,hdE,_⟩ := hE.dimensions a hrN
      have hv : replayReqI r ∈ Finset.Icc 1 (replayReqN r) ∧ (payload=true → (replayReqMsg r).length=lam) := h
      have hPhase : (encBin 0).length ≤ 1 := by decide
      have hStartEq : semanticGarbStart (sourceReplayDims P sC lam) lam payload r =
          (garbBootSeed a.N (replayReqI r) (c46InLen P lam a.N) (replayReqMsg r) r.1,
            BeyondDS.tup [encNat (sC lam a.N (P.n lam a.N) (P.q lam a.N)),encNat (c46InLen P lam a.N)]) := by
        have hOK : decBin (fword 1 r.2) ∈ Finset.Icc 1 (decBin (fword 0 r.2)) ∧
          (payload=true → (fword 2 r.2).length=lam) := hv
        unfold semanticGarbStart
        dsimp only
        rw [if_pos hOK]
        simp only [sourceReplayDims,fword,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ]
        rfl
      rw [hStartEq,hp]
      unfold garbBootSeed
      simp only [BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        List.length_cons,List.length_nil,add_zero]
      change (encNat (c46InLen P lam (replayReqN r))).length ≤ B at hdE
      change (encNat (sC lam (replayReqN r) (P.n lam (replayReqN r)) (P.q lam (replayReqN r)))).length ≤ B at hdS
      dsimp only [a]
      constructor <;> omega
    · have hn : ¬(decBin (fword 1 r.2) ∈ Finset.Icc 1 (decBin (fword 0 r.2)) ∧
          (payload=true → (fword 2 r.2).length=lam)) := h
      unfold semanticGarbStart
      dsimp only
      rw [if_neg hn]
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  have hStartLaw :
      D.activate lam [] (BeyondDS.tup []) =
        (A.activate lam [] (BeyondDS.tup [])).map (semanticGarbStart (sourceReplayDims P sC lam) lam payload) := by
    apply garbReplayActivate_of_law
    · change (AvgPHETH.uniformDist _).map
          (fun t => garbReplayStart A o payload (encNat lam,t)) = _
      apply garbReplayStart_uniform A o payload lam _ _ (by omega)
      intro N hN
      exact hDims ⟨lam,N,hLam,hN⟩
    · exact hStartWidth
  apply fullFiniteGarbReplay P c hP K sC hK H F G A D payload lam hLam hSpare hStartLaw _ _ simulated
  · intro r hr hR
    dsimp only
    obtain ⟨hrN,hrI,hrMsg,hrState⟩ := start_fields_bounded A lam r hr
    have hN : 1 ≤ replayReqN r := (Finset.mem_Icc.mp hR.1).1.trans (Finset.mem_Icc.mp hR.1).2
    let a : C46Input := ⟨lam,replayReqN r,hLam,hN⟩
    obtain ⟨hdS,hdE,_⟩ := hE.dimensions a hrN
    obtain ⟨hCoins,hPacked⟩ := hE.boot a hrN
    change pBoot.eval a.code.length ≤ B at hCoins
    have hCoins' : pBoot.eval a.code.length ≤ p.eval lam := hCoins.trans (by omega)
    have hRaw := garbBoot_uniform P sC F G A o payload p a (replayReqI r)
      (c46InLen P lam a.N) (replayReqMsg r) r.1 (encNat lam) (hBoot a _ hCoins')
    apply garbReplayActivate_of_law _ _ _ _ _ _ _ _ hRaw
    intro out hOut
    obtain ⟨nonce,hn,h₁⟩ := (PMF.mem_support_bind_iff _ _ _).1 hOut
    obtain ⟨crs,hCr,h₂⟩ := (PMF.mem_support_bind_iff _ _ _).1 h₁
    obtain ⟨key,hKey,h₃⟩ := (PMF.mem_support_bind_iff _ _ _).1 h₂
    obtain ⟨mask,hMask,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₃
    let ctx : GarbReplayContext := ⟨lam,a.N,replayReqI r,replayReqMsg r,c46InLen P lam a.N,nonce,crs,key,mask⟩
    have hPackedB := hPacked _ (replay_boot_member P sC F G a nonce crs key mask hn hCr hKey hMask)
    change (BeyondDS.tup [nonce,crs,key,mask]).length ≤ B at hPackedB
    have hctx : ctx.code.length ≤ 32*B :=
      context_width ctx B hB (hrN.trans hAB) (hrI.trans hAB) (hrMsg.trans hAB) hdE hPackedB
    rw [hp]
    exact boot_parsed_width _ ctx _ B hctx hAB (hrState.trans hAB)
      ((replay_tup_field_length (fields := [nonce,crs,key,mask]) (w:=crs) (by simp)).trans hPackedB)
      ((replay_tup_field_length (fields := [nonce,crs,key,mask]) (w:=nonce) (by simp)).trans hPackedB)
      ((replay_tup_field_length (fields := [nonce,crs,key,mask]) (w:=mask) (by simp)).trans hPackedB)
  · intro r hr hR
    dsimp only
    intro gk hGk nonce hNonce crs hCr key hKey mask hMask
    have hN : 1 ≤ replayReqN r := (Finset.mem_Icc.mp hR.1).1.trans (Finset.mem_Icc.mp hR.1).2
    let a : C46Input := ⟨lam,replayReqN r,hLam,hN⟩
    let ctx : GarbReplayContext := ⟨lam,a.N,replayReqI r,replayReqMsg r,c46InLen P lam a.N,nonce,crs,key,mask⟩
    obtain ⟨hrN,hrI,hrMsg,hrState⟩ := start_fields_bounded A lam r hr
    obtain ⟨hdS,hdE,_⟩ := hE.dimensions a hrN
    have hel : ctx.ell ≤ B := by
      have h : ctx.ell ≤ (encNat ctx.ell).length := by simp [encNat]
      exact h.trans hdE
    have hbPack := (hE.boot a hrN).2 _ (replay_boot_member P sC F G a nonce crs key mask hNonce hCr hKey hMask)
    have hctx := context_width ctx B hB (hrN.trans hAB) (hrI.trans hAB) (hrMsg.trans hAB) hdE hbPack
    have circuitReq (i : ℕ) (msg : Str) (h : queryAccepts ctx i msg ∨
        i=ctx.target ∧ (msg.length=ctx.lam ∨ payload=true ∧ msg=ctx.message)) :
        i ≤ a.N ∧ msg.length ≤ max a.lam (A.p.eval a.lam) := by
      rcases h with h|⟨rfl,hlen⟩
      · exact ⟨(Finset.mem_Icc.mp h.1).2,h.2.2.le.trans (le_max_left _ _)⟩
      · refine ⟨(Finset.mem_Icc.mp hR.1).2,?_⟩
        rcases hlen with hm|⟨_,rfl⟩
        · exact hm.le.trans (le_max_left _ _)
        · exact hrMsg.trans (le_max_right _ _)
    have circuitWidth (i : ℕ) (msg : Str) (h : queryAccepts ctx i msg ∨
        i=ctx.target ∧ (msg.length=ctx.lam ∨ payload=true ∧ msg=ctx.message)) :
        pCir.eval (skEncInputCode (ctx.lam,ctx.N,ctx.crs,[],i,msg)).length ≤ B ∧
          ∀ C ∈ (finiteFixedChallengeCircuit P K (ctx.lam,ctx.N,ctx.crs,[],i,msg)).support, C.code.length ≤ B :=
      hE.circuit a hrN crs hCr i (circuitReq i msg h).1 msg (circuitReq i msg h).2
    refine ⟨B,?_,fun S => hE.garbledInput a hrN gk hGk crs S⟩
    apply garbReplay_protocolActivation P K H F A o ctx payload p B hN
      (show A.p.eval lam+lam ≤ p.eval lam by omega)
    · intro i mu hh
      exact hCir _ _ ((circuitWidth i mu hh).1.trans (by change B ≤ p.eval lam-(A.p.eval lam+lam); omega))
    · exact hInput
    · exact hPrf
    · intro Ct
      have h := hE.equiv a hrN nonce key mask hNonce hKey hMask Ct
      change pSim.eval (BeyondDS.tup [key,xorStr mask Ct]).length ≤ B at h
      exact hSim _ _ _ (h.trans (by change B ≤ p.eval lam-A.p.eval lam; omega))
    · intro fuel hFuel s w out hOut
      change _ ≤ p.eval lam ∧ _ ≤ p.eval lam
      rw [hp]
      exact garbProtocolAction_width P K H A ctx payload B hB (by change lam ≤ B; omega) hAB hel hel hctx
        (fun i mu hh => (circuitWidth i mu hh).2) fuel hFuel s w out hOut
    · intro s hs x hx C hC
      obtain ⟨mu,hMu,hCirc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hC
      have hm : mu.length=ctx.lam ∨ payload=true ∧ mu=ctx.message := by
        cases h : payload
        · exact Or.inl (garbFair_support_length (by simpa only [h,Bool.false_eq_true,if_false] using hMu))
        · exact Or.inr ⟨rfl,by simpa only [h,if_true,PMF.mem_support_pure_iff] using hMu⟩
      change _ ≤ p.eval lam ∧ _ ≤ p.eval lam
      rw [hp]
      exact garbChallengeFrame_width A ctx B hAB hctx s hs x hx C
        ((circuitWidth ctx.target mu (Or.inr ⟨rfl,hm⟩)).2 C hCirc)
    · have hc : max (garbInputWord []).length (max (garbGuessWord false).length (garbGuessWord true).length) ≤ 200 := by decide
      change _ ≤ p.eval lam
      omega
    · have hc : (BeyondDS.tup [encBin 6]).length ≤ 200 := by decide
      change _ ≤ p.eval lam
      omega
    · have hc : (garbCircuitWord dummyFigure.code).length ≤ 200 := by decide
      change _ ≤ p.eval lam
      omega

private theorem garbReplay_abs_of_point_bounds (p q : PMF Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : p true ≤ q true + ENNReal.ofReal ε) (h₂ : q true ≤ p true + ENNReal.ofReal ε) :
    |(p true).toReal - (q true).toReal| ≤ ε := by
  have hp := p.apply_ne_top true
  have hq := q.apply_ne_top true
  have h₁' := (ENNReal.toReal_le_toReal hp (ENNReal.add_ne_top.mpr ⟨hq,ENNReal.ofReal_ne_top⟩)).2 h₁
  have h₂' := (ENNReal.toReal_le_toReal hq (ENNReal.add_ne_top.mpr ⟨hp,ENNReal.ofReal_ne_top⟩)).2 h₂
  rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hε] at h₁'
  rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hε] at h₂'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Parameter validity ensures a strict tag guard eventually, uniformly over all
positive recipient counts. The proof uses the k=0 correctness margin at lambda at least two. -/
theorem validParams_eventually_strictGuard (P : Params) (c : ℕ) (hP : P.Valid c) :
    ∃ start, ∀ lam ≥ start, ∀ N ≥ 1, 4*P.B lam N+3 < P.q lam N := by
  obtain ⟨start,hs⟩ := hP.2.2.2.2 0
  refine ⟨max 2 start,?_⟩
  intro lam hlam N hN
  have hTwo : 2 ≤ lam := (le_max_left _ _).trans hlam
  have h := hs lam ((le_max_right _ _).trans hlam) N hN
  have hReal : (lam : ℝ) * (4*(P.B lam N : ℝ)+2) ≤ (P.q lam N : ℝ) := by
    simpa only [pow_zero,one_mul] using h
  have hNat : lam * (4*P.B lam N+2) ≤ P.q lam N := by exact_mod_cast hReal
  have hTwice := (Nat.mul_le_mul_right (4*P.B lam N+2) hTwo).trans hNat
  omega

private theorem garbReplay_point_gap_le_one (p q : PMF Bool) :
    |(p true).toReal-(q true).toReal| ≤ 1 := by
  have hp := (ENNReal.toReal_le_toReal (p.apply_ne_top true) ENNReal.one_ne_top).2 (p.coe_le_one true)
  have hq := (ENNReal.toReal_le_toReal (q.apply_ne_top true) ENNReal.one_ne_top).2 (q.coe_le_one true)
  simp only [ENNReal.toReal_one] at hp hq
  have hp' := ENNReal.toReal_nonneg (a := p true)
  have hq' := ENNReal.toReal_nonneg (a := q true)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The published blind garbling premise suffices for the exact Hybrid 3–4
computational transition, via a uniform native experiment reduction. -/
private theorem proveHybrid34Negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (hF : F.Efficient) (G : Garb)
    (hGE : G.Efficient) (hG : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsHybrid34 P K sC H F G payload false A lam) true).toReal -
        ((ppsHybrid34 P K sC H F G payload true A lam) true).toReal| := by
  obtain ⟨D,hD,hReplay⟩ := actualGarbReplay_equivalence P c hP K sC hK H hH F hF G hGE hG A hA payload
  obtain ⟨start,hGuard⟩ := validParams_eventually_strictGuard P c hP
  obtain ⟨e,hE,hStep⟩ := finitePpsHybrid34_approx P c hP K sC H F G A start hGuard
  let rate (lam : ℕ) := ((e.eval lam : ℕ) : ℝ)*((2:ℝ)^lam)⁻¹
  let ε (lam : ℕ) := if start ≤ lam then rate lam else 1
  have hε : NoisyOWMPC.Negligible ε := by
    refine ⟨fun lam => by unfold ε; split; exact hE.1 lam; norm_num,?_⟩
    intro k hk
    obtain ⟨bound,hb⟩ := hE.2 k hk
    refine ⟨max start bound,fun lam hlam => ?_⟩
    rw [show ε lam = rate lam from if_pos ((le_max_left _ _).trans hlam)]
    exact hb lam ((le_max_right _ _).trans hlam)
  apply pps_garb_transition_of_native_replay P K sC H F G hG payload A D hD ε hε
  intro lam hlam simulated
  rw [hReplay lam hlam simulated,abs_sub_comm]
  by_cases hCut : start ≤ lam
  · rw [show ε lam = rate lam from if_pos hCut]
    have hRate : ENNReal.ofReal (rate lam) = (↑(e.eval lam) : ℝ≥0∞)*coinError lam := by
      unfold coinError rate
      rw [ENNReal.ofReal_mul (by positivity)]
      simp [one_div]
    have hApprox := hStep lam hCut payload simulated ({true} : Set Bool)
    rw [← hRate,PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton] at hApprox
    exact garbReplay_abs_of_point_bounds _ _ (hE.1 lam) hApprox.1 hApprox.2
  · rw [show ε lam = 1 from if_neg hCut]
    exact garbReplay_point_gap_le_one _ _

end PPSLattice.FiniteCoins

open PPSLattice PPSLattice.FiniteCoins
theorem solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (hF : F.Efficient) (G : Garb)
    (hGE : G.Efficient) (hG : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsHybrid34 P K sC H F G payload false A lam) true).toReal -
        ((ppsHybrid34 P K sC H F G payload true A lam) true).toReal| := by
  exact proveHybrid34Negligible P c hP K sC hK H hH F hF G hGE hG payload A hA
