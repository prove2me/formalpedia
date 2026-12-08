-- Prove2me | solution 1 for PPSLattice.FiniteCoins.rawCipherRecode_properties
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:41:52.52912+00:00
-- url     : https://prove2.me/submissions/f64563e2-cbbf-448f-9967-cba6a149ac4d

import Definitions.hex_40.hex_b3.Def_PPSLattice_RawCipherRecode
import Definitions.hex_da.hex_6e.Def_PPSLattice_PPS_Efficient
import Definitions.hex_40.hex_84.Def_PPSLattice_PPS_FullyCompact
import Definitions.hex_47.hex_eb.Def_PPSLattice_PPS_Correct
import Definitions.hex_85.hex_b3.Def_PPSLattice_PPS_ModeInd
import Definitions.hex_b7.hex_31.Def_PPSLattice_PPS_PayloadHiding
import Definitions.hex_b0.hex_25.Def_PPSLattice_PPS_PkUniform
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable

open QAlgorithms.Complexity
set_option autoImplicit false

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal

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

theorem rawToCipherTuple_append (lam : ℕ) (t T : Str) (h : t.length = lam) :
    rawToCipherTuple lam (t ++ T) = BeyondDS.tup [t,T] := by
  unfold rawToCipherTuple
  rw [← h, List.take_left, List.drop_left]

@[simp] theorem tupleCipherToRaw_tup (t T : Str) : tupleCipherToRaw (BeyondDS.tup [t,T]) = t ++ T := by
  simp [tupleCipherToRaw]

/-- The raw and tuple ciphertext representations are inverse on well-formed tuple ciphertexts. -/
theorem rawToCipherTuple_tupleCipherToRaw (lam : ℕ) (t T : Str) (h : t.length = lam) :
    rawToCipherTuple lam (tupleCipherToRaw (BeyondDS.tup [t, T])) = BeyondDS.tup [t,T] := by
  rw [tupleCipherToRaw_tup, rawToCipherTuple_append _ _ _ h]

private theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hzero : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    rw [hzero, zero_mul, zero_mul]

/-- Ciphertext re-encoding preserves pointwise decryption and therefore perfect correctness
when the original encryptor produces only tuples with the stated first-field length. -/
theorem rawCipherRecode_correct (E : PPS) (hCorrect : E.Correct)
    (hShape : ∀ lam N crs msk i mu, ∀ ct ∈ (E.skEnc lam N crs msk i mu).support,
      ∃ t T : Str, t.length = lam ∧ ct = BeyondDS.tup [t,T]) :
    (rawCipherRecode E).Correct := by
  intro lam N hlam hN S hS i hi mu hmu
  refine Eq.trans ?_ (hCorrect lam N hlam hN S hS i hi mu hmu)
  apply congrArg (fun p : PMF Bool => p true)
  apply bind_congr_support
  intro crs _
  apply bind_congr_support
  intro msk _
  change ((E.skEnc lam N crs msk i mu).map tupleCipherToRaw).bind _ = _
  rw [PMF.bind_map]
  apply bind_congr_support
  intro ct hct
  obtain ⟨t,T,ht,rfl⟩ := hShape lam N crs msk i mu ct hct
  change (E.kgen lam N crs msk S).map (fun sk => decide (E.decode lam N crs S sk i
    (rawToCipherTuple lam (tupleCipherToRaw (BeyondDS.tup [t,T]))) = some mu)) = _
  rw [rawToCipherTuple_tupleCipherToRaw _ _ _ ht]

end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins

private theorem tupleCipherToRaw_length_le (w : Str) : (tupleCipherToRaw w).length ≤ 2 * w.length := by
  unfold tupleCipherToRaw
  rw [List.length_append, two_mul]
  exact Nat.add_le_add (BeyondDS.untup_field_length_le w 0) (BeyondDS.untup_field_length_le w 1)

/-- Re-encoding ciphertexts preserves full compactness for arbitrary PPS objects. One increment
in the exponent absorbs the linear length bound, even on malformed ciphertext words. -/
theorem rawCipherRecode_fullyCompact (E : PPS) (h : E.FullyCompact) : (rawCipherRecode E).FullyCompact := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c+1, ?_⟩
  intro lam N hlam hN hNbig crs hcrs
  let L := lam + Nat.clog 2 N + 2
  have hL : 2 ≤ L := by dsimp [L]; omega
  have mono : L^c ≤ L^(c+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hscale : ∀ w : Str, w.length ≤ L^c → (tupleCipherToRaw w).length ≤ L^(c+1) := by
    intro w hw
    calc
      _ ≤ 2 * w.length := tupleCipherToRaw_length_le w
      _ ≤ L * L^c := Nat.mul_le_mul hL hw
      _ = _ := by rw [pow_succ, Nat.mul_comm]
  obtain ⟨h1, h2⟩ := hc lam N hlam hN hNbig crs hcrs
  refine ⟨h1.trans mono, ?_⟩
  intro msk hmsk
  obtain ⟨hMsk, hPk, hSk, hKey⟩ := h2 msk hmsk
  refine ⟨hMsk.trans mono, ?_, ?_, ?_⟩
  · intro i hi ct hct
    change ct ∈ ((E.pkEnc lam N crs i).map tupleCipherToRaw).support at hct
    obtain ⟨original, horiginal, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hct
    exact hscale original (hPk i hi original horiginal)
  · intro i hi mu hmu ct hct
    change ct ∈ ((E.skEnc lam N crs msk i mu).map tupleCipherToRaw).support at hct
    obtain ⟨original, horiginal, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hct
    exact hscale original (hSk i hi mu hmu original horiginal)
  · intro S hS sk hsk
    exact (hKey S hS sk hsk).trans mono

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem stock_of_listPoly {f : Str → Str} (h : Poly f) : PolyTimeComputable f :=
  ⟨((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).stock⟩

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

theorem tupleCipherToRaw_poly : PolyTimeComputable tupleCipherToRaw := by
  apply stock_of_listPoly
  unfold tupleCipherToRaw
  fun_prop

private def updateDecodeCode (w : Str) : Str :=
  let p := BeyondDS.untup w
  let t := p.getD 0 []
  let lam := BeyondDS.decNat t
  let raw := p.getD 6 []
  let ct := rawToCipherTuple lam raw
  BeyondDS.tup [t,p.getD 1 [],p.getD 2 [],p.getD 3 [],p.getD 4 [],p.getD 5 [],ct]

private theorem updateDecodeCode_poly : PolyTimeComputable updateDecodeCode := by
  apply stock_of_listPoly
  unfold updateDecodeCode rawToCipherTuple
  dsimp only
  fun_prop

/-- The raw ciphertext re-encoding also preserves exact finite-coin sampler implementations
and the deterministic decoder runtime of any efficient PPS. -/
theorem rawCipherRecode_efficient (E : PPS) (h : E.Efficient) : (rawCipherRecode E).Efficient := by
  obtain ⟨hCrs,hMsk,hPk,hKey,hSk,hDec⟩ := h
  refine ⟨hCrs,hMsk,pptSampler_map tupleCipherToRaw tupleCipherToRaw_poly hPk,
    hKey,pptSampler_map tupleCipherToRaw tupleCipherToRaw_poly hSk,?_⟩
  obtain ⟨M,hM,hAgree⟩ := hDec
  refine ⟨fun w => M (updateDecodeCode w), compose_stock hM updateDecodeCode_poly, ?_⟩
  rintro ⟨lam,N,crs,S,sk,i,ct⟩
  simpa [updateDecodeCode, rawCipherRecode] using hAgree (lam,N,crs,S,sk,i,rawToCipherTuple lam ct)

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def challengePhase : Str := [true]
private def queryPhase : Str := [true,true]
private def keyPhase : Str := [true,true,true]

private def wrapState (phase : Str) (left : ℕ) (s : Str) : Str :=
  BeyondDS.tup [phase,List.replicate left true,s]

private def challengeRecode (input : Str) : Str :=
  let fields := BeyondDS.untup input
  BeyondDS.tup [fields.getD 0 [], tupleCipherToRaw (fields.getD 1 [])]

private def recodeInput (phase input : Str) : Str :=
  if phase.length = 1 then challengeRecode input
  else if phase.length = 2 then tupleCipherToRaw input else input

private def keyMove (move : Str) : Bool :=
  let tag := (BeyondDS.untup move).getD 0 []
  decide (tag.length = 2) && !(tag.getD 0 false) && tag.getD 1 false

private def followingPhase (move : Str) : Str :=
  if keyMove move then keyPhase else queryPhase

private def wrappedStep (A : RestrictedDec.Adversary) (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let timeCode := fields.getD 0 []
  let k := A.p.eval (BeyondDS.decNat timeCode)
  let st := fields.getD 1 []
  let input := fields.getD 2 []
  let coin := (fields.getD 3 []).take k
  let stateFields := BeyondDS.untup st
  let initial := st.isEmpty
  let phase := stateFields.getD 0 []
  let left := stateFields.getD 1 []
  let state := stateFields.getD 2 []
  if !initial && left.isEmpty then
    BeyondDS.tup [[], if phase.length = 3 then BeyondDS.tup [[false,false]] else []]
  else
    let out := BeyondDS.untup (A.f (BeyondDS.tup [timeCode,state,
      if initial then input else recodeInput phase input,coin]))
    let nextState := (out.getD 0 []).take k
    let move := (out.getD 1 []).take k
    let phase' := if initial then challengePhase else followingPhase move
    let left' := if initial then coin.map (fun _ => true) else left.drop 1
    BeyondDS.tup [BeyondDS.tup [phase',left',nextState],move]

private noncomputable def wrappedAdversary (A : RestrictedDec.Adversary) : RestrictedDec.Adversary :=
  ⟨wrappedStep A, 4 * A.p + 20⟩

private theorem wrapped_clock (A : RestrictedDec.Adversary) (lam : ℕ) :
    (wrappedAdversary A).p.eval lam = 4 * A.p.eval lam + 20 := by
  simp [wrappedAdversary]

private theorem phase_length (move : Str) : (followingPhase move).length ≤ 3 := by
  simp [followingPhase, keyPhase, queryPhase]
  split <;> decide

private theorem length_selfDelim (w : Str) : (BeyondDS.selfDelim w).length = 2 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (b :: b :: BeyondDS.selfDelim w).length = _
    simp only [List.length_cons, ih]
    omega

private theorem wrapState_length (phase : Str) (left k : ℕ) (s : Str)
    (hphase : phase.length ≤ 3) (hleft : left ≤ k) (hs : s.length ≤ k) :
    (wrapState phase left s).length ≤ 4*k+20 := by
  simp [wrapState, BeyondDS.tup, length_selfDelim]
  omega

private theorem wrapState_not_empty (phase : Str) (left : ℕ) (s : Str) :
    (wrapState phase left s).isEmpty = false := by
  apply List.isEmpty_eq_false_iff.mpr
  intro h
  have hl := congrArg List.length h
  simp [wrapState, BeyondDS.tup, length_selfDelim] at hl

private theorem wordClock_le (A : RestrictedDec.Adversary) (lam : ℕ) :
    A.p.eval lam ≤ (wrappedAdversary A).p.eval lam := by rw [wrapped_clock]; omega

private def activatePoint (A : RestrictedDec.Adversary) (lam : ℕ) (s input coins : Str) : Str × Str :=
  let out := BeyondDS.untup (A.f (BeyondDS.tup [encNat lam,s,input,coins]))
  ((out.getD 0 []).take (A.p.eval lam), (out.getD 1 []).take (A.p.eval lam))

private theorem activation_eq (A : RestrictedDec.Adversary) (lam : ℕ) (s input : Str) :
    A.activate lam s input = (AvgPHETH.uniformDist (A.p.eval lam)).map (activatePoint A lam s input) := by
  unfold RestrictedDec.Adversary.activate AvgPHETH.uniformDist
  rw [PMF.map_comp]
  rfl

private theorem activatePoint_state_len (A : RestrictedDec.Adversary) (lam : ℕ) (s input coin : Str) :
    (activatePoint A lam s input coin).1.length ≤ A.p.eval lam := by
  simp [activatePoint, List.length_take]

private theorem activatePoint_move_len (A : RestrictedDec.Adversary) (lam : ℕ) (s input coin : Str) :
    (activatePoint A lam s input coin).2.length ≤ A.p.eval lam := by
  simp [activatePoint, List.length_take]

private theorem wrappedPoint_start (A : RestrictedDec.Adversary) (lam : ℕ) (input coin : Str)
    (hc : A.p.eval lam ≤ coin.length) :
    activatePoint (wrappedAdversary A) lam [] input coin =
      let out := activatePoint A lam [] input (coin.take (A.p.eval lam))
      (wrapState challengePhase (A.p.eval lam) out.1, out.2) := by
  let out := activatePoint A lam [] input (coin.take (A.p.eval lam))
  have hs : (wrapState challengePhase (A.p.eval lam) out.1).length ≤ (wrappedAdversary A).p.eval lam := by
    rw [wrapped_clock]
    exact wrapState_length _ _ _ _ (by decide) le_rfl (activatePoint_state_len ..)
  have hm : out.2.length ≤ (wrappedAdversary A).p.eval lam :=
    (activatePoint_move_len ..).trans (wordClock_le A lam)
  have hcoin : (coin.take (A.p.eval lam)).map (fun _ => true) =
      List.replicate (A.p.eval lam) true := by simp [List.map_const', Nat.min_eq_left hc]
  unfold activatePoint
  have hW : (wrappedAdversary A).f = wrappedStep A := rfl
  rw [hW]
  simp only [wrappedStep, BeyondDS.untup_tup_checked, List.getD_cons_zero, List.getD_cons_succ,
    BeyondDS.decNat_encNat_checked, List.isEmpty_nil, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, hcoin, show BeyondDS.untup [] = [] from rfl, List.getD_nil]
  exact Prod.ext (List.take_of_length_le hs) (List.take_of_length_le hm)

private theorem untup_wrapState (phase : Str) (left : ℕ) (s : Str) :
    BeyondDS.untup (wrapState phase left s) = [phase,List.replicate left true,s] := by
  simp [wrapState]

private theorem wrappedPoint_cont (A : RestrictedDec.Adversary) (lam left : ℕ) (phase s input coin : Str)
    (hl : left + 1 ≤ A.p.eval lam) :
    activatePoint (wrappedAdversary A) lam (wrapState phase (left+1) s) input coin =
      let out := activatePoint A lam s (recodeInput phase input) (coin.take (A.p.eval lam))
      (wrapState (followingPhase out.2) left out.1, out.2) := by
  let out := activatePoint A lam s (recodeInput phase input) (coin.take (A.p.eval lam))
  have hs : (wrapState (followingPhase out.2) left out.1).length ≤ (wrappedAdversary A).p.eval lam := by
    rw [wrapped_clock]
    exact wrapState_length _ _ _ _ (phase_length _) (by omega) (activatePoint_state_len ..)
  have hm : out.2.length ≤ (wrappedAdversary A).p.eval lam :=
    (activatePoint_move_len ..).trans (wordClock_le A lam)
  unfold activatePoint
  have hW : (wrappedAdversary A).f = wrappedStep A := rfl
  rw [hW]
  simp only [wrappedStep, BeyondDS.untup_tup_checked, untup_wrapState,
    List.getD_cons_zero, List.getD_cons_succ, BeyondDS.decNat_encNat_checked,
    wrapState_not_empty, Bool.not_false, Bool.true_and, List.isEmpty_replicate, Nat.succ_ne_zero,
    decide_false, Bool.false_eq_true, ↓reduceIte, List.drop_replicate, Nat.add_sub_cancel]
  exact Prod.ext (List.take_of_length_le hs) (List.take_of_length_le hm)

@[fun_prop] private theorem poly_unframe : Poly tupleCipherToRaw :=
  PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable tupleCipherToRaw_poly

@[fun_prop] private theorem poly_challengeRecode : Poly challengeRecode := by
  unfold challengeRecode
  dsimp only
  fun_prop

@[fun_prop] private theorem poly_recodeInput : Poly (fun x : Str × Str => recodeInput x.1 x.2) := by
  unfold recodeInput
  fun_prop

@[fun_prop] private theorem poly_keyMove : Poly keyMove := by
  unfold keyMove
  dsimp only
  fun_prop

@[fun_prop] private theorem poly_followingPhase : Poly followingPhase := by
  unfold followingPhase
  fun_prop

private theorem wrappedAdversary_valid (A : RestrictedDec.Adversary) (hA : A.Valid) :
    (wrappedAdversary A).Valid := by
  have hAf : Poly A.f := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hA
  change PolyTimeComputable (wrappedStep A)
  apply stock_of_listPoly
  unfold wrappedStep
  dsimp only
  fun_prop

private theorem following_query (move : Str) (i : ℕ) (mu : Str)
    (h : decPMove move = .query i mu) : followingPhase move = queryPhase := by
  unfold decPMove at h
  dsimp only at h
  split at h <;> simp_all [followingPhase, keyMove]

private theorem following_set (move : Str) (S : Finset ℕ)
    (h : decPMove move = .setS S) : followingPhase move = keyPhase := by
  unfold decPMove at h
  dsimp only at h
  split at h <;> simp_all [followingPhase, keyMove]

private theorem wrappedActivate_start (A : RestrictedDec.Adversary) (lam : ℕ) (input : Str) :
    (wrappedAdversary A).activate lam [] input = (A.activate lam [] input).map
      (fun out => (wrapState challengePhase (A.p.eval lam) out.1,out.2)) := by
  let f : Str × Str → Str × Str := fun out => (wrapState challengePhase (A.p.eval lam) out.1,out.2)
  rw [activation_eq, activation_eq A]
  change (AvgPHETH.uniformDist ((wrappedAdversary A).p.eval lam)).map
    (activatePoint (wrappedAdversary A) lam [] input) = ((AvgPHETH.uniformDist (A.p.eval lam)).map _).map f
  have hp : (AvgPHETH.uniformDist ((wrappedAdversary A).p.eval lam)).map
      (activatePoint (wrappedAdversary A) lam [] input) =
      (AvgPHETH.uniformDist ((wrappedAdversary A).p.eval lam)).map
        (f ∘ activatePoint A lam [] input ∘ (fun coin => coin.take (A.p.eval lam))) := by
    simp only [AvgPHETH.uniformDist, PMF.map_comp]
    apply congrArg (fun g => (PMF.uniformOfFintype (Fin ((wrappedAdversary A).p.eval lam) → Bool)).map g)
    funext b
    exact wrappedPoint_start A lam input (List.ofFn b) (by simpa only [List.length_ofFn] using wordClock_le A lam)
  rw [hp, ← PMF.map_comp, ← PMF.map_comp, uniformDist_take _ _ (wordClock_le A lam)]

private theorem wrappedActivate_cont (A : RestrictedDec.Adversary) (lam left : ℕ)
    (phase s input : Str) (hl : left + 1 ≤ A.p.eval lam) :
    (wrappedAdversary A).activate lam (wrapState phase (left+1) s) input =
      (A.activate lam s (recodeInput phase input)).map
        (fun out => (wrapState (followingPhase out.2) left out.1,out.2)) := by
  rw [activation_eq, activation_eq A]
  rw [show activatePoint (wrappedAdversary A) lam (wrapState phase (left+1) s) input =
      (fun out => (wrapState (followingPhase out.2) left out.1,out.2)) ∘
        activatePoint A lam s (recodeInput phase input) ∘ (fun coin => coin.take (A.p.eval lam)) from
    funext (fun coin => wrappedPoint_cont A lam left phase s input coin hl)]
  rw [← PMF.map_comp, ← PMF.map_comp, uniformDist_take _ _ (wordClock_le A lam)]

private def stopMove (phase : Str) : Str :=
  if phase.length = 3 then BeyondDS.tup [[false,false]] else []

private theorem wrappedActivate_stop (A : RestrictedDec.Adversary) (lam : ℕ) (phase s input : Str) :
    (wrappedAdversary A).activate lam (wrapState phase 0 s) input = PMF.pure ([],stopMove phase) := by
  have hMove : (stopMove phase).length ≤ (wrappedAdversary A).p.eval lam := by
    rw [wrapped_clock]
    unfold stopMove
    split <;> simp [BeyondDS.tup, length_selfDelim]
  rw [activation_eq]
  have hEq : activatePoint (wrappedAdversary A) lam (wrapState phase 0 s) input =
      Function.const Str ([],stopMove phase) := by
    funext coin
    simp only [activatePoint, show (wrappedAdversary A).f = wrappedStep A from rfl, wrappedStep,
      BeyondDS.untup_tup_checked, untup_wrapState, List.getD_cons_zero, List.getD_cons_succ,
      wrapState_not_empty, Bool.not_false, Bool.true_and, List.replicate_zero, List.isEmpty_nil, ↓reduceIte,
      List.take_nil, Function.const_apply]
    change ([], (stopMove phase).take (Polynomial.eval lam (wrappedAdversary A).p)) = ([],stopMove phase)
    rw [List.take_of_length_le hMove]
  rw [hEq, PMF.map_const]

private theorem ppsRun_wrapped (E : PPS) (A : RestrictedDec.Adversary) (lam N : ℕ) (crs msk : Str)
    (istar : ℕ) (payload : Bool) (fuel overhead : ℕ) (hf : fuel ≤ A.p.eval lam)
    (phase s input : Str) (hp : phase = challengePhase ∨ phase = queryPhase) :
    ppsRun E (wrappedAdversary A) lam N crs msk istar payload (fuel+(overhead+1))
      (wrapState phase fuel s) input =
    ppsRun (rawCipherRecode E) A lam N crs msk istar payload fuel s (recodeInput phase input) := by
  induction fuel generalizing phase s input with
  | zero =>
    rw [Nat.zero_add, ppsRun, ppsRun, wrappedActivate_stop, PMF.pure_bind]
    rcases hp with rfl | rfl <;> rfl
  | succ fuel ih =>
    rw [show fuel + 1 + (overhead + 1) = (fuel + (overhead + 1)) + 1 by omega, ppsRun, ppsRun]
    rw [wrappedActivate_cont _ _ _ _ _ _ hf, PMF.bind_map]
    apply congrArg (fun f => (A.activate lam s (recodeInput phase input)).bind f)
    funext r
    simp only [Function.comp_def]
    cases hm : decPMove r.2 with
    | guess b => rfl
    | query i mu =>
      rw [following_query r.2 i mu hm]
      by_cases valid : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos valid, rawCipherRecode, PMF.bind_map]
        apply congrArg (fun f => (E.skEnc lam N crs msk i mu).bind f)
        funext ct
        have h := ih (by omega) queryPhase r.1 ct (Or.inr rfl)
        rw [show recodeInput queryPhase ct = tupleCipherToRaw ct from rfl] at h
        exact h
      · simp only [if_neg valid]
        have h := ih (by omega) queryPhase r.1 [] (Or.inr rfl)
        rw [show recodeInput queryPhase [] = [] from rfl] at h
        exact h
    | setS S =>
      rw [following_set r.2 S hm]
      by_cases valid : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos valid, rawCipherRecode]
        apply congrArg (fun f => (E.kgen lam N crs msk S).bind f)
        funext sk
        cases fuel with
        | zero =>
          simp only [wrappedActivate_stop, PMF.pure_bind]
          rfl
        | succ left =>
          rw [wrappedActivate_cont _ _ _ _ _ _ (by omega), PMF.bind_map]
          simp [recodeInput, keyPhase, Function.comp_def]
      · simp only [if_neg valid]

private theorem ppsGame_wrapped (payload : Bool) (E : PPS) (A : RestrictedDec.Adversary) (lam : ℕ) :
    ppsGame payload E (wrappedAdversary A) lam = ppsGame payload (rawCipherRecode E) A lam := by
  unfold ppsGame
  rw [wrappedActivate_start, PMF.bind_map]
  apply congrArg (fun f => (A.activate lam [] (BeyondDS.tup [])).bind f)
  funext r
  simp only [Function.comp_def]
  let fs := BeyondDS.untup r.2
  let N := decBin (fs.getD 0 [])
  let i := decBin (fs.getD 1 [])
  let mu := fs.getD 2 []
  by_cases hOK : i ∈ Finset.Icc 1 N ∧ (payload = true → mu.length = lam)
  · simp only [fs, N, i, mu] at hOK
    simp only [if_pos hOK, rawCipherRecode]
    apply congrArg (fun f => (PMF.uniformOfFintype Bool).bind f)
    funext b
    apply congrArg (fun f => (E.gsetup lam N).bind f)
    funext crs
    apply congrArg (fun f => (E.mskgen lam N crs).bind f)
    funext msk
    let chal := if b then (if payload then PMF.pure mu else AvgPHETH.uniformDist lam).bind
        (E.skEnc lam N crs msk i) else E.pkEnc lam N crs i
    have hChal : (if b then (if payload then PMF.pure mu else AvgPHETH.uniformDist lam).bind
        (fun m => (E.skEnc lam N crs msk i m).map tupleCipherToRaw)
        else (E.pkEnc lam N crs i).map tupleCipherToRaw) = chal.map tupleCipherToRaw := by
      cases b <;> simp [chal, PMF.map_bind]
    change chal.bind _ = _ 
    rw [hChal, PMF.bind_map]
    apply congrArg (fun f => chal.bind f)
    funext ct
    simp only [Function.comp_def]
    congr 1
    have he : (wrappedAdversary A).p.eval lam = A.p.eval lam + (3 * A.p.eval lam + 19 + 1) := by
      rw [wrapped_clock]
      omega
    rw [he]
    have h := ppsRun_wrapped E A lam N crs msk i payload (A.p.eval lam) (3*A.p.eval lam+19)
      le_rfl challengePhase r.1 (BeyondDS.tup [crs,ct]) (Or.inl rfl)
    rw [show recodeInput challengePhase (BeyondDS.tup [crs,ct]) =
        BeyondDS.tup [crs,tupleCipherToRaw ct] by simp [recodeInput,challengePhase,challengeRecode]] at h
    exact h
  · simp only [fs, N, i, mu] at hOK
    simp only [if_neg hOK]

/-- The exact reactive games are invariant under replacing framed ciphertexts by raw concatenation. -/
theorem rawCipherRecode_security (E : PPS) :
    (E.ModeInd → (rawCipherRecode E).ModeInd) ∧ (E.PayloadHiding → (rawCipherRecode E).PayloadHiding) := by
  constructor
  · intro h A hA
    have hB := h (wrappedAdversary A) (wrappedAdversary_valid A hA)
    simpa only [ppsGame_wrapped] using hB
  · intro h A hA
    have hB := h (wrappedAdversary A) (wrappedAdversary_valid A hA)
    simpa only [ppsGame_wrapped] using hB


end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins

theorem _root_.solution (E : PPS) :
    (E.Efficient → (rawCipherRecode E).Efficient) ∧
    (E.FullyCompact → (rawCipherRecode E).FullyCompact) ∧
    ((∀ lam N crs msk i mu, ∀ ct ∈ (E.skEnc lam N crs msk i mu).support,
        ∃ t T : Str, t.length = lam ∧ ct = BeyondDS.tup [t,T]) →
      E.Correct → (rawCipherRecode E).Correct) ∧
    ((∃ L : ℕ → ℕ → ℕ, ∀ lam N, 1 ≤ lam → 1 ≤ N →
        ∀ crs ∈ (E.gsetup lam N).support, ∀ i ∈ Finset.Icc 1 N,
          E.pkEnc lam N crs i = (AvgPHETH.uniformDist lam).bind
            (fun t => (AvgPHETH.uniformDist (L lam N)).map (fun T => BeyondDS.tup [t,T]))) →
      (rawCipherRecode E).PkUniform) ∧
    (E.ModeInd → (rawCipherRecode E).ModeInd) ∧
    (E.PayloadHiding → (rawCipherRecode E).PayloadHiding) := by
  refine ⟨rawCipherRecode_efficient E, rawCipherRecode_fullyCompact E,
    fun hShape hCorrect => rawCipherRecode_correct E hCorrect hShape, ?_,
    (rawCipherRecode_security E).1, (rawCipherRecode_security E).2⟩
  rintro ⟨L,hL⟩
  refine ⟨fun lam N => lam + L lam N, ?_⟩
  intro lam N hlam hN crs hcrs i hi
  change (E.pkEnc lam N crs i).map tupleCipherToRaw = _
  rw [hL lam N hlam hN crs hcrs i hi, PMF.map_bind, ← uniformDist_bind_append]
  apply congrArg (fun f => (AvgPHETH.uniformDist lam).bind f)
  funext t
  rw [PMF.map_comp]
  exact congrArg (fun g => (AvgPHETH.uniformDist (L lam N)).map g)
    (funext (tupleCipherToRaw_tup t))

end PPSLattice.FiniteCoins

#print axioms solution
