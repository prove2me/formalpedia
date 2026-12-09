-- Prove2me | solution 1 for PPSLattice.lweRegime_exists_valid_finite_params_with_positive_smudging
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:47:02.862774+00:00
-- url     : https://prove2.me/submissions/ca5ab4b3-0453-4f2d-83c4-b55890d40108

import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_73.hex_2b.Thm_PPSLattice_lweHardFor_of_paired_dimensions
import Theorems.hex_83.hex_c9.Thm_PPSLattice_dmax_le_one_add_four_clog
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_8f.hex_25.Def_PPSLattice_lweSample
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Definitions.hex_91.hex_2f.Def_RestrictedDec_Adversary
import Definitions.hex_a4.hex_ba.Def_PPSLattice_encMat
import Mathlib.Data.Nat.Pairing
import Definitions.hex_26.hex_45.Def_PPSLattice_Params
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Definitions.hex_5a.hex_3c.Def_PPSLattice_LWEHardFor
import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard
import Definitions.hex_49.hex_6d.Def_PPSLattice_LWERegime
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid

section LWEHardForSampleCap
set_option autoImplicit false

namespace BeyondDS
open QAlgorithms.Complexity

theorem tup_two_length (a b : Str) : (tup [a,b]).length = 2*a.length+2*b.length+4 := by
  simp [tup, selfDelim]
  omega

end BeyondDS

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

theorem encNat_len (n : ℕ) : (encNat n).length = n+1 := by simp [encNat]

end PPSLattice
end LWEHardForSampleCap

section LWEPublicEntropy
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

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

theorem uniformZq_is_uniform (q : ℕ) [NeZero q] :
    uniformZq q = PMF.uniformOfFintype (ZMod q) := by
  classical
  have hn : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne q))⟩
  ext a
  rw [uniformZq, MinSumClust.unifOr, dif_pos hn, PMF.map_apply,
    tsum_eq_single a.val]
  · simp [PMF.uniformOfFinset_apply, ZMod.val_lt a,
      PMF.uniformOfFintype_apply, ZMod.card]
  · intro b hb
    by_cases h : b < q
    · apply if_neg
      intro he
      apply hb
      rw [he, ZMod.val_natCast_of_lt h]
    · simp [PMF.uniformOfFinset_apply, h]

theorem uniformMat_is_uniform (q n m : ℕ) [NeZero q] :
    uniformMat q n m = PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)) := by
  unfold uniformMat
  rw [uniformZq_is_uniform, iidVec_uniformOfFintype, iidVec_uniformOfFintype]
  exact map_uniformOfFintype_equiv Matrix.of

/-- Both LWE worlds have the independent uniform public-matrix marginal. -/
theorem lweSample_matrix_marginal (q n m : ℕ) (χ : ℝ) (real : Bool) :
    (lweSample q n m χ real).map Prod.fst = uniformMat q n m := by
  unfold lweSample
  rw [PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  rw [show (fun A : Matrix (Fin n) (Fin m) (ZMod q) =>
      (if real then
        (iidVec (uniformZq q) n).bind (fun s =>
          (iidVec (dGaussZq q χ) m).map (fun e j => (∑ i, s i * A i j) + e j))
        else iidVec (uniformZq q) m).map (fun _ => A)) = PMF.pure by
    funext A
    exact PMF.map_const _ A]
  exact PMF.bind_pure _

/-- The image event for a deterministic $k$-coin sampler has probability
one under the sampler and probability at most $2^k/q^{nm}$ under the LWE
public-matrix marginal, in either world. -/
theorem lwe_public_matrix_coin_bound (q n m k : ℕ) [NeZero q]
    (χ : ℝ) (real : Bool) (f : (Fin k → Bool) → Matrix (Fin n) (Fin m) (ZMod q)) :
    ((PMF.uniformOfFintype (Fin k → Bool)).map f).toOuterMeasure (Set.range f) = 1 ∧
      ((lweSample q n m χ real).map Prod.fst).toOuterMeasure (Set.range f) ≤
        (2 ^ k : ℝ≥0∞) / (q : ℝ≥0∞) ^ (n*m) := by
  classical
  constructor
  · apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    rw [PMF.support_map]
    exact Set.image_subset_range _ _
  · rw [lweSample_matrix_marginal, uniformMat_is_uniform]
    rw [PMF.toOuterMeasure_uniformOfFintype_apply]
    have hMat :
        Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) = q^(n*m) := by
      rw [← Fintype.card_congr Matrix.of]
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [← pow_mul, Nat.mul_comm]
    rw [hMat, Nat.cast_pow]
    apply ENNReal.div_le_div_right
    have h := Fintype.card_range_le f
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact_mod_cast h

end PPSLattice
end LWEPublicEntropy

section LWEFairCoinBlocks
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity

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
    rw [Nat.mul_succ, Nat.add_comm (k*m) k, ← uniformDist_append, PMF.map_bind, iidVec, PMF.bind_map]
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
end LWEFairCoinBlocks

section ResidueBitCodec
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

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

theorem poly_testBit : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  have h : Poly (fun x : ℕ × ℕ => (x.1.bits[x.2]?).getD false) := by
    exact Poly.list_getD_comp false (Poly.comp poly_binaryDigits Poly.fst) Poly.snd
  exact ⟨h.program.congr _ (fun x => by rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]; rfl)⟩

/-- The fixed-width little-endian encoding of residues has a uniform
polynomial-time binary-machine implementation. -/
theorem poly_residueBits : Poly (fun x : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 x.1) x.2) := by
  let code : ℕ × ℕ → List Bool := fun x =>
    (List.range (x.1 - 1).bits.length).map (x.2.testBit)
  have h : Poly code := by
    unfold code
    have hbit : Poly (fun x : (ℕ × ℕ) × ℕ => x.1.2.testBit x.2) :=
      Poly.comp (f := fun a : ℕ × ℕ => a.1.testBit a.2)
        (g := fun x : (ℕ × ℕ) × ℕ => (x.1.2, x.2)) poly_testBit (by fun_prop)
    have hbs : Poly (fun x : ℕ × ℕ => (x.1 - 1).bits) :=
      Poly.comp (f := Nat.bits) (g := fun x : ℕ × ℕ => x.1 - 1)
        poly_binaryDigits (by fun_prop)
    have hi : Poly (fun x : ℕ × ℕ => List.range (x.1 - 1).bits.length) :=
      Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices hbs
    exact Poly.list_map hbit hi
  exact ⟨h.program.congr _ (fun x => by simp [code, AvoidPlast.fixedBits, clog_two_eq_size_pred,
    Nat.size_eq_bits_len])⟩

theorem wordValue_testBit (xs : List Bool) (i : ℕ) :
    (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    have hvalue : Word.value (b :: xs) = Nat.bit b (Word.value xs) := by
      rw [Word.value_cons, Nat.bit_val]
      omega
    rw [hvalue]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]

/-- Decoding a fixed-width bit string recovers the original number whenever
it fits in the encoded width. -/
theorem wordValue_fixedBits (w v : ℕ) (hfit : v < 2 ^ w) :
    Word.value (AvoidPlast.fixedBits w v) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [wordValue_testBit]
  by_cases hi : i < w
  · simp [AvoidPlast.fixedBits, hi]
  · have hlt : v < 2 ^ i := hfit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [AvoidPlast.fixedBits, hi, Nat.testBit_eq_false_of_lt hlt]

end PPSLattice
end ResidueBitCodec

section LWEInverterWrapper
namespace PPSLattice
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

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

end PPSLattice
end LWEInverterWrapper

section LWEWireIntegrity
set_option autoImplicit false

namespace BeyondDS

open QAlgorithms.Complexity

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
end LWEWireIntegrity

section MatrixResidueCodec
set_option autoImplicit false

namespace PPSLattice
namespace MatrixResidueCodec

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Request := ℕ × Str × Str × Str

private theorem poly_clog_two : Poly (Nat.clog 2) := by
  have h : Poly (fun q : ℕ => ((q - 1).bits).length) :=
    Poly.comp (f := List.length) Poly.list_length
      (Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop))
  exact ⟨h.program.congr _ (fun q => by rw [clog_two_eq_size_pred, Nat.size_eq_bits_len])⟩

private theorem poly_take : Poly (fun x : Str × ℕ => x.1.take x.2) :=
  ⟨PolyProgram.listTake encodeBool false⟩

private theorem poly_drop : Poly (fun x : Str × ℕ => x.1.drop x.2) :=
  ⟨PolyProgram.listDrop encodeBool false⟩

attribute [local fun_prop] poly_clog_two poly_take poly_drop poly_wordValue poly_residueBits

/-- Read a cell in the row-major fixed-width code. Requests carry the row and
column counts as lengths of unary clock lists. Missing bits read as zero. -/
def readCell (p : (Request × ℕ) × ℕ) : ℕ :=
  let width := Nat.clog 2 p.1.1.1
  let colCount := p.1.1.2.2.1.length
  let data := p.1.1.2.2.2
  let row := (data.drop (p.1.2 * (colCount * width))).take (colCount * width)
  Word.value ((row.drop (p.2 * width)).take width)

theorem poly_readCell : Poly readCell := by
  let width : (Request × ℕ) × ℕ → ℕ := fun p => Nat.clog 2 p.1.1.1
  let cols : (Request × ℕ) × ℕ → ℕ := fun p => p.1.1.2.2.1.length
  have hw : Poly width :=
    Poly.comp (f := Nat.clog 2) (g := fun p : (Request × ℕ) × ℕ => p.1.1.1)
      poly_clog_two (by fun_prop)
  have hc : Poly cols := by
    unfold cols
    fun_prop
  have hd : Poly (fun p : (Request × ℕ) × ℕ => p.1.1.2.2.2) := by fun_prop
  have hi : Poly (fun p : (Request × ℕ) × ℕ => p.1.2) := by fun_prop
  have hj : Poly (fun p : (Request × ℕ) × ℕ => p.2) := Poly.snd
  have hlen : Poly (fun p => cols p * width p) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hc hw)
  have hoff : Poly (fun p => p.1.2 * (cols p * width p)) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hi hlen)
  have hrow := Poly.comp (f := fun x : Str × ℕ => x.1.take x.2) poly_take
    (Poly.pair (Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop (Poly.pair hd hoff)) hlen)
  have hcell := Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop
    (Poly.pair hrow (Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hj hw)))
  exact Poly.comp (f := Word.value) poly_wordValue
    (Poly.comp (f := fun x : Str × ℕ => x.1.take x.2) poly_take (Poly.pair hcell hw))

/-- Decode all cells, producing the residue matrix as a list of rows. -/
def decode (p : Request) : List (List ℕ) :=
  (List.range p.2.1.length).map fun i =>
    (List.range p.2.2.1.length).map fun j => readCell ((p, i), j)

theorem poly_decode : Poly decode := by
  unfold decode
  apply Poly.list_map
  · apply Poly.list_map
    · exact poly_readCell
    · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)
  · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)

/-- Encode a list of rows as a packed fixed-width bit string. -/
def encode (p : ℕ × List (List ℕ)) : Str :=
  p.2.flatMap fun row => row.flatMap fun x => AvoidPlast.fixedBits (Nat.clog 2 p.1) x

theorem poly_encode : Poly encode := by
  unfold encode
  apply Poly.list_flatMap
  · apply Poly.list_flatMap
    · exact Poly.comp (f := fun x : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 x.1) x.2)
        (g := fun x : ((ℕ × List (List ℕ)) × List ℕ) × ℕ => (x.1.1.1, x.2))
        poly_residueBits (by fun_prop)
    · fun_prop
  · fun_prop

private theorem flatten_length_fixed {α : Type} {a : ℕ}
    (f : Fin a → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) :
    (List.ofFn f).flatten.length = a * w := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf, ih _ (fun _ => hf _)]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem flatten_read_fixed {α : Type} {a : ℕ}
    (f : Fin a → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) (i : Fin a) :
    ((List.ofFn f).flatten.drop (i.val * w)).take w = f i := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [← hf 0]
    · rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← hf 0,
        List.drop_left, hf 0]
      exact ih _ (fun k => hf k.succ) j

private theorem length_fixedBits (w v : ℕ) : (AvoidPlast.fixedBits w v).length = w := by
  simp [AvoidPlast.fixedBits]

private theorem length_encVec (q b : ℕ) (v : Fin b → ZMod q) :
    (encVec q v).length = b * Nat.clog 2 q := by
  exact flatten_length_fixed _ _ (fun _ => length_fixedBits _ _)

theorem encode_matrix {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encode (q, List.ofFn (fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val)) =
      encMat q A := by
  unfold encode encMat encVec
  simp [List.flatMap, List.map_ofFn, Function.comp_def]

theorem readCell_matrix {q a b : ℕ} [NeZero q] (A : Matrix (Fin a) (Fin b) (ZMod q))
    (rs cs : Str) (_hrs : rs.length = a) (hcs : cs.length = b) (i : Fin a) (j : Fin b) :
    readCell (((q,rs,cs,encMat q A), i.val), j.val) = (A i j).val := by
  simp only [readCell, hcs, encMat]
  rw [flatten_read_fixed (fun i : Fin a => encVec q (A i)) _ (fun _ => length_encVec q b _) i]
  unfold encVec
  rw [flatten_read_fixed (fun j : Fin b => AvoidPlast.fixedBits (Nat.clog 2 q) (A i j).val)
    _ (fun _ => length_fixedBits _ _) j]
  exact wordValue_fixedBits _ _ ((ZMod.val_lt _).trans_le (Nat.le_pow_clog (show 1 < 2 by decide) q))

/-- Decoding a packed matrix returns its canonical residue representatives. -/
theorem decode_matrix {q a b : ℕ} [NeZero q] (A : Matrix (Fin a) (Fin b) (ZMod q))
    (rs cs : Str) (hrs : rs.length = a) (hcs : cs.length = b) :
    decode (q, rs, cs, encMat q A) =
      List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val := by
  have hRange {α : Type} (n : ℕ) (f : ℕ → α) :
      (List.range n).map f = List.ofFn fun i : Fin n => f i := by
    apply List.ext_getElem <;> simp
  unfold decode
  simp only [hrs, hcs, hRange]
  congr 1
  funext i
  congr 1
  funext j
  exact readCell_matrix A rs cs hrs hcs i j

end MatrixResidueCodec
end PPSLattice
end MatrixResidueCodec

section LWEFiniteChallenge
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal BigOperators

/-- The serialized observation consumed by the mission's LWE distinguisher. -/
def lweWire {n m : ℕ} (q : ℕ) (p : Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q)) : Str :=
  BeyondDS.tup [encMat q p.1,encVec q p.2]

end PPSLattice
end LWEFiniteChallenge

section LWEExactTupleProgram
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
end LWEExactTupleProgram

section LWETuplePacked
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
end LWETuplePacked

section LWECandidateMachine
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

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

theorem nat_size_poly : Poly Nat.size := by
  have h := Poly.comp (f := List.length) Poly.list_length poly_binaryDigits
  exact ⟨h.program.congr _ (by intro n; simp [Function.comp_def,Nat.size_eq_bits_len])⟩

end PPSLattice
end LWECandidateMachine

section LWEHardForReactive
namespace PPSLattice
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial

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
end LWEHardForReactive

section LWEHardForPairing
set_option autoImplicit false

namespace PPSLattice
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

/-- Pair the security parameter and the recipient-count width before selecting
the LWE dimension, so each dimension identifies a unique original game bin. -/
def pairedDimension (a lam width : ℕ) : ℕ :=
  (Nat.pair lam width+2)^(2^a)

theorem pairedDimension_ge (a lam width : ℕ) : lam ≤ pairedDimension a lam width := by
  unfold pairedDimension
  calc
    _ ≤ Nat.pair lam width+2 := (Nat.left_le_pair lam width).trans (by omega)
    _ = (Nat.pair lam width+2)^1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow a 2 (by decide))

theorem pairedDimension_pos (a lam width : ℕ) : 0 < pairedDimension a lam width := by
  unfold pairedDimension
  positivity

theorem pairedDimension_upper (a lam width : ℕ) :
    pairedDimension a lam width ≤ (lam+width+2)^(2*(2^a)) := by
  unfold pairedDimension
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have h := Nat.pair_lt_max_add_one_sq lam width
  have hB : max lam width+2 ≤ lam+width+2 := by
    apply Nat.add_le_add_right
    exact max_le (by omega) (by omega)
  have hB' := Nat.pow_le_pow_left hB 2
  calc
    _ ≤ (max lam width+2)^2 := by
      have he : (max lam width+2)^2 = (max lam width+1)^2 + (2*max lam width+3) := by ring
      rw [he]
      omega
    _ ≤ _ := hB'

theorem pairedDimension_poly (a : ℕ) : Poly (fun p : ℕ × ℕ => pairedDimension a p.1 p.2) := by
  have hp : Poly (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := by unfold Nat.pair; fun_prop
  have hpow := poly_eval_polynomial ((X+C (2:ℕ))^ (2^a))
  exact Poly.comp (by simpa using hpow : Poly fun x : ℕ => (x+2)^(2^a)) hp

end PPSLattice
end LWEHardForPairing

section LWEHardForBins
namespace PPSLattice
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

theorem decBin_eq_wordValue (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    change Nat.bit a (decBin as) = a.toNat+2*Word.value as
    rw [ih]
    cases a <;> simp [Nat.bit, Nat.add_comm]

end PPSLattice
end LWEHardForBins

section PPSPairedParamsCode
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

/-- The paired parameter family inherits its modulus and ordinary Gaussian
width from the base dimension-indexed LWE family. -/
def pairedParams (q χ : ℕ → ℕ) (a : ℕ) : Params :=
  let n := fun lam N => pairedDimension a lam (Nat.clog 2 N)
  let mod := fun lam N => q (n lam N)
  ⟨n, mod, (fun lam N => χ (n lam N)), (fun lam N => 2^((mod lam N).size/4)),
    (fun lam N => 2^((mod lam N).size/2))⟩

private theorem poly_clog2_for_params : Poly (Nat.clog 2) := by
  have h := Poly.comp (f := Nat.size) nat_size_poly (show Poly (fun k : ℕ => k-1) by fun_prop)
  exact ⟨h.program.congr _ (fun n => by simp [clog_two_eq_size_pred])⟩

private def dimFromPair (a : ℕ) (w : Str) : ℕ :=
  let f := BeyondDS.untup w
  pairedDimension a ((f.getD 0 []).length-1) (Nat.clog 2 (decBin (f.getD 1 [])))

private theorem dimFromPair_poly (a : ℕ) : Poly (dimFromPair a) := by
  have hg (i : ℕ) : Poly (fun w : Str => (BeyondDS.untup w).getD i []) :=
    Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)
  have hNat := Poly.comp (f := fun w : Str => w.length-1) (by fun_prop) (hg 0)
  have hWidth := Poly.comp (f := Nat.clog 2) poly_clog2_for_params
    (Poly.comp (f := decBin) ⟨poly_wordValue.program.congr _ (fun w => (decBin_eq_wordValue w).symm)⟩ (hg 1))
  exact Poly.comp (f := fun p : ℕ × ℕ => pairedDimension a p.1 p.2)
    (pairedDimension_poly a) (Poly.pair hNat hWidth)

private theorem dimFromPair_eq (a lam N : ℕ) :
    dimFromPair a (BeyondDS.tup [encNat lam,encBin N]) = pairedDimension a lam (Nat.clog 2 N) := by
  unfold dimFromPair
  rw [BeyondDS.tuple_leftInverse]
  simp [encNat_len,decBin_eq_wordValue,encBin,Word.value_bits]

private noncomputable def pairedDimClock (a : ℕ) (w : Str) : Str :=
  let cap := List.replicate (((X+C 2)^ (2*2^a)).eval w.length) false
  cap.take (dimFromPair a w)

private theorem pairedDimClock_poly (a : ℕ) : Poly (pairedDimClock a) :=
  takeBits_poly (poly_falseClock_eval _) (dimFromPair_poly a)

private theorem pairedDimClock_eq (a lam N : ℕ) :
    (pairedDimClock a (BeyondDS.tup [encNat lam,encBin N])).length =
      pairedDimension a lam (Nat.clog 2 N) := by
  have hBits : Nat.clog 2 N ≤ (encBin N).length := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    simpa [encBin,Nat.size_eq_bits_len] using (Nat.lt_size_self N).le
  have hSize : lam+Nat.clog 2 N ≤ (BeyondDS.tup [encNat lam,encBin N]).length := by
    rw [BeyondDS.tup_two_length,encNat_len]
    omega
  have hD := (pairedDimension_upper a lam (Nat.clog 2 N)).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hSize 2) (2*2^a))
  simp [pairedDimClock,dimFromPair_eq,Nat.min_eq_left hD]

private theorem poly_toPolyTime {f : Str → Str} (hf : Poly f) : PolyTimeComputable f :=
  ⟨((BooleanLists.packProgram.comp hf.program).comp BooleanLists.unpackProgram).stock⟩

private def paramsInput (x : ℕ × ℕ) : Str := BeyondDS.tup [encNat x.1,encBin x.2]

private theorem pairedQCode {f : ℕ → ℕ} (a : ℕ) (fCode : Str → Str) (hf : Poly fCode)
    (hEq : ∀ n, fCode (encNat n) = encBin (f n)) :
    ∃ F : Str → Str, Poly F ∧ ∀ x : ℕ × ℕ, F (paramsInput x) = encBin (f (pairedDimension a x.1 (Nat.clog 2 x.2))) := by
  refine ⟨fun w => fCode (encNat (pairedDimClock a w).length),?_,?_⟩
  · exact Poly.comp (f := fCode) hf (Poly.comp (f := fun w : Str => encNat w.length)
      encNatLength_poly (pairedDimClock_poly a))
  · intro x
    simp [paramsInput,pairedDimClock_eq,hEq]

/-- Turns a binary length witness into the bit string of 2 to a fraction of
that length. The output length is linear in the input bits. -/
def binaryLengthPower (den : ℕ) (w : Str) : Str :=
  (w.take (w.length/den)).map (fun _ => false) ++ [true]

theorem binaryLengthPower_poly (den : ℕ) : Poly (binaryLengthPower den) := by
  have hDen : Poly (fun p : ℕ × ℕ => p.1/p.2) := ⟨PolyProgram.natDiv⟩
  have hLen := Poly.comp (f := fun p : ℕ × ℕ => p.1/p.2) hDen
    (Poly.pair (show Poly (fun w : Str => w.length) by fun_prop) (Automatic.Poly.const den))
  have hTake := takeBits_poly Poly.identity hLen
  have hMap := Poly.list_map (f:=fun (_ : Str) (_ : Bool) => false) (Automatic.Poly.const false) hTake
  exact Poly.comp (f := fun p : Str × Str => p.1++p.2) Poly.list_append
    (Poly.pair hMap (Automatic.Poly.const ([true] : Str)))

theorem binaryLengthPower_eq (den : ℕ) (w : Str) :
    binaryLengthPower den w = encBin (2^(w.length/den)) := by
  have hle := Nat.div_le_self w.length den
  rw [binaryLengthPower]
  simp only [List.map_const', List.length_take, Nat.min_eq_left hle]
  let xs : Str := List.replicate (w.length/den) false ++ [true]
  have hv₀ : Word.value (List.replicate (w.length/den) false) = 0 :=
    Word.value_zero _ |>.2 (by simp)
  have hv : Word.value xs = 2^(w.length/den) := by simp [xs,Word.value_append,hv₀]
  have hLast : xs.getLast? ≠ some false := by simp [xs]
  exact (Word.bits_value xs hLast).symm.trans (by rw [hv]; rfl)

/-- All five published parameter functions have exact uniform TM2
implementations in the original unary/binary input convention. -/
theorem pairedParams_codes
    (hConvert : ∀ {f : Str → Str}, PolyTimeComputable f → Poly f)
    (q χ : ℕ → ℕ) (a : ℕ)
    (hq : PolyTimeOn encNat (fun n => encBin (q n)))
    (hχ : PolyTimeOn encNat (fun n => encBin (χ n))) :
    ∀ f ∈ [(pairedParams q χ a).n,(pairedParams q χ a).q,(pairedParams q χ a).chi,
      (pairedParams q χ a).chit,(pairedParams q χ a).B],
      PolyTimeOn paramsInput (fun x => encBin (f x.1 x.2)) := by
  obtain ⟨qCode,hQ,hQeq⟩ := hq
  obtain ⟨χCode,hC,hCeq⟩ := hχ
  obtain ⟨Q,hQ',hQE⟩ := pairedQCode a qCode (hConvert hQ) hQeq
  obtain ⟨C,hC',hCE⟩ := pairedQCode a χCode (hConvert hC) hCeq
  have hD := Poly.comp (f := encBin) poly_binaryDigits (dimFromPair_poly a)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun w => encBin (dimFromPair a w), poly_toPolyTime hD, ?_⟩
    intro x
    simp [paramsInput,dimFromPair_eq,pairedParams]
  · exact ⟨Q,poly_toPolyTime hQ',hQE⟩
  · exact ⟨C,poly_toPolyTime hC',hCE⟩
  · refine ⟨binaryLengthPower 4 ∘ Q, poly_toPolyTime
      (Poly.comp (f := binaryLengthPower 4) (binaryLengthPower_poly 4) hQ'),?_⟩
    intro x
    simp [Function.comp_def,hQE,binaryLengthPower_eq,pairedParams,encBin,Nat.size_eq_bits_len]
  · refine ⟨binaryLengthPower 2 ∘ Q, poly_toPolyTime
      (Poly.comp (f := binaryLengthPower 2) (binaryLengthPower_poly 2) hQ'),?_⟩
    intro x
    simp [Function.comp_def,hQE,binaryLengthPower_eq,pairedParams,encBin,Nat.size_eq_bits_len]

end PPSLattice
end PPSPairedParamsCode

section LWEBlockCapacity
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

def CoarseBound (f : ℕ → ℕ) : Prop := ∃ d : ℕ, ∀ k, f k ≤ (k+2)^d

private theorem CoarseBound.const (a : ℕ) : CoarseBound (fun _ => a) := by
  refine ⟨a,fun k => ?_⟩
  have ht : a < (2 : ℕ)^a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ]
      omega
  exact ht.le.trans (Nat.pow_le_pow_left (by omega) a)

private theorem CoarseBound.id : CoarseBound (fun k => k) := by
  exact ⟨1,fun k => by simp⟩

private theorem CoarseBound.add {f g : ℕ → ℕ} (hf : CoarseBound f) (hg : CoarseBound g) :
    CoarseBound (fun n => f n+g n) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  refine ⟨max d e+1,fun k => ?_⟩
  change f k+g k ≤ _
  have ht : 0 < k+2 := by omega
  have h1 := (hd k).trans (Nat.pow_le_pow_right ht (le_max_left d e))
  have h2 := (he k).trans (Nat.pow_le_pow_right ht (le_max_right d e))
  calc
    _ ≤ (k+2)^max d e * 2 := by omega
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)

private theorem CoarseBound.mul {f g : ℕ → ℕ} (hf : CoarseBound f) (hg : CoarseBound g) :
    CoarseBound (fun n => f n*g n) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  exact ⟨d+e,fun k => by rw [pow_add]; exact Nat.mul_le_mul (hd k) (he k)⟩

private theorem CoarseBound.mono {f g : ℕ → ℕ} (h : ∀ k, f k ≤ g k)
    (hg : CoarseBound g) : CoarseBound f := by
  obtain ⟨d,hd⟩ := hg
  exact ⟨d,fun k => (h k).trans (hd k)⟩

private theorem CoarseBound.pow {f : ℕ → ℕ} (hf : CoarseBound f) (m : ℕ) :
    CoarseBound (fun n => (f n)^m) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d*m, fun k => by rw [pow_mul]; exact Nat.pow_le_pow_left (hd k) m⟩

private theorem CoarseBound.size {f : ℕ → ℕ} (hf : CoarseBound f) :
    CoarseBound (fun n => (f n).size) := by
  have hs (x : ℕ) : x < (2 : ℕ)^x := by
    induction x with
    | zero => simp
    | succ x ih =>
      have hp : 0 < (2 : ℕ)^x := by positivity
      rw [pow_succ]
      omega
  exact hf.mono (fun k => Nat.size_le.mpr (hs (f k)))

private theorem CoarseBound.eval (p : Polynomial ℕ) :
    CoarseBound (fun k => p.eval (k+1)) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simpa only [Polynomial.eval_add] using ha.add hb
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using
      (CoarseBound.const c).mul ((CoarseBound.id.add (CoarseBound.const 1)).pow n)

theorem polynomial_coarseBound (p : Polynomial ℕ) : CoarseBound p.eval :=
  (CoarseBound.eval p).mono (fun k => OAI.MetricKMedian.Binary.polynomial_eval_mono p (by omega))


end PPSLattice
end LWEBlockCapacity

section PPSRawNoise
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

theorem modulusBitLength_coarse (q : ℕ → ℕ) (qCode : Str → Str) (hQ : Poly qCode)
    (hQeq : ∀ n, qCode (encNat n) = encBin (q n)) :
    ∃ d : ℕ, ∀ n, (q n).size ≤ (n+2)^d := by
  let P : PolyProgram id id qCode :=
    (BooleanLists.packProgram.comp hQ.program).comp BooleanLists.unpackProgram
  obtain ⟨d,hd⟩ := polynomial_coarseBound (P.sizeBound.comp (X+C 1))
  refine ⟨d,fun n => ?_⟩
  have h := P.length_bound (encNat n)
  change (qCode (encNat n)).length ≤ P.sizeBound.eval (encNat n).length at h
  rw [hQeq,encNat_len] at h
  change (q n).bits.length ≤ P.sizeBound.eval (n+1) at h
  rw [Nat.size_eq_bits_len] at h
  exact h.trans (by simpa using hd n)

private theorem power_mono {x k l : ℕ} (hx : 0 < x) (h : k ≤ l) : x^k ≤ x^l :=
  Nat.pow_le_pow_right hx h

/-- A shared explicit exponent for the smudging and finite-correctness
polynomial factors before using the stretched-exponential modulus. -/
def parameterNoiseExponent (a c k ell : ℕ) : ℕ :=
  (k+5*a+10+2*((a+1)*c)) + (4*((a+1)*c))*ell

private theorem nat_pow_mul_le {x a b u v : ℕ} (ha : a ≤ x^u) (hb : b ≤ x^v) :
    a*b ≤ x^(u+v) := by rw [pow_add]; exact Nat.mul_le_mul ha hb

/-- Bounds the gadget width, the smudging prefactor, the finite error
without the smudging component, and the polynomial correctness multiplier. -/
theorem rawNoise_under_depth (a c k n lam ell σ q d : ℕ)
    (hLam : lam ≤ n) (hEll : ell ≤ n)
    (hσ : σ ≤ (n+2)^a) (hq : q.size ≤ (n+2)^a)
    (hD : d ≤ 1+4*ell) :
    let m := n*Nat.clog 2 q
    let E := (n+2)^parameterNoiseExponent a c k ell
    m ≤ E ∧
    lam^k*σ*(max 1 ell)*m*m^(c*(d+1)) ≤ E ∧
    ell*m*m*(2*σ^2+lam)*m^(c*(d+1)) ≤ E ∧
    lam^(k+1) ≤ E := by
  let x := n+2
  let m := n*Nat.clog 2 q
  let W := (a+1)*c*(4*ell+2)
  let E := parameterNoiseExponent a c k ell
  have hx : 0 < x := by dsimp [x]; omega
  have hclog : Nat.clog 2 q ≤ x^a := by
    rw [clog_two_eq_size_pred]
    exact (Nat.size_le_size (Nat.sub_le ..)).trans hq
  have hnX : n ≤ x^1 := by simp [x]
  have hLamX : lam ≤ x^1 := hLam.trans hnX
  have hEllX : ell ≤ x^1 := hEll.trans hnX
  have hEllMax : max 1 ell ≤ x^1 := max_le (by simpa only [pow_one] using (Nat.succ_le_of_lt hx)) hEllX
  have hm : m ≤ x^(a+1) := by
    simpa [m, Nat.add_comm] using nat_pow_mul_le hnX hclog
  have hW : m^(c*(d+1)) ≤ x^W := by
    calc
      _ ≤ (x^(a+1))^(c*(d+1)) := Nat.pow_le_pow_left hm _
      _ = x^((a+1)*(c*(d+1))) := (pow_mul ..).symm
      _ ≤ _ := by
        apply power_mono hx
        dsimp [W]
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
  have hLamPow (j : ℕ) : lam^j ≤ x^j := by simpa using Nat.pow_le_pow_left hLamX j
  have ht : 2*σ^2+lam ≤ x^(2*a+2) := by
    have hs : σ^2 ≤ x^(2*a) := by
      simpa [pow_mul,Nat.mul_comm] using Nat.pow_le_pow_left hσ 2
    have h2 : (2 : ℕ) ≤ x := by dsimp [x]; omega
    have hs2 : 2*σ^2 ≤ x^(2*a+1) := by
      calc
        _ ≤ x*(x^(2*a)) := Nat.mul_le_mul h2 hs
        _ = _ := by rw [pow_succ,Nat.mul_comm]
    have hLamPow2 : lam ≤ x^(2*a+1) := hLamX.trans (power_mono hx (by omega))
    calc
      _ ≤ 2*x^(2*a+1) := by omega
      _ ≤ x*x^(2*a+1) := Nat.mul_le_mul_right _ h2
      _ = _ := by
        rw [show 2*a+2 = (2*a+1)+1 by omega]
        exact (Nat.mul_comm _ _).trans (pow_succ x (2*a+1)).symm
  have he : E = k+5*a+10+W := by
    dsimp [E,W,parameterNoiseExponent]
    ring
  change m ≤ x^E ∧ lam^k*σ*(max 1 ell)*m*m^(c*(d+1)) ≤ x^E ∧
    ell*m*m*(2*σ^2+lam)*m^(c*(d+1)) ≤ x^E ∧ lam^(k+1) ≤ x^E
  refine ⟨hm.trans (power_mono hx (by omega)),?_,?_,(hLamPow _).trans (power_mono hx (by omega))⟩
  · exact (nat_pow_mul_le (nat_pow_mul_le (nat_pow_mul_le (nat_pow_mul_le (hLamPow k) hσ) hEllMax) hm) hW).trans
      (power_mono hx (by omega))
  · exact (nat_pow_mul_le (nat_pow_mul_le (nat_pow_mul_le (nat_pow_mul_le hEllX hm) hm) ht) hW).trans
      (power_mono hx (by omega))

end PPSLattice
end PPSRawNoise

section PPSModulusMargins
set_option autoImplicit false

namespace PPSLattice

theorem modulus_size_gt {q : ℕ} {t : ℝ} (ht : (2 : ℝ)^t ≤ q) :
    t < (q.size : ℝ) := by
  apply (Real.rpow_lt_rpow_left_iff (show 1 < (2 : ℝ) by norm_num)).mp
  rw [Real.rpow_natCast]
  exact ht.trans_lt (by exact_mod_cast Nat.lt_size_self q)

/-- The quarter- and half-bit-length powers leave room for the smudging
interval, the finite-correctness guard, and an additional stretched-exponential
factor on the published correctness inequality. -/
theorem modulus_margins {q : ℕ} {t : ℝ} (ht : 64 ≤ t) (hqt : (2 : ℝ)^t ≤ q) :
    let U : ℕ := 2^(q.size/4)
    let B : ℕ := 2^(q.size/2)
    (2 : ℝ)^(t/16) ≤ U ∧
    (2 : ℝ)^(t/16) * U ≤ (B : ℝ)/2 ∧
    (U : ℝ) ≤ (B : ℝ)/2 ∧
    (2 : ℝ)^(t/16) * (4*(B : ℝ)+2) ≤ q ∧
    4*B+3 < q := by
  let b := q.size
  let u := b/4
  let v := b/2
  let U : ℕ := 2^u
  let B : ℕ := 2^v
  have hb : t < (b : ℝ) := modulus_size_gt hqt
  have hbNat : 1 ≤ b := by exact_mod_cast (show (1:ℝ) ≤ b by linarith)
  have hqSize : (2 : ℕ)^(b-1) ≤ q := Nat.lt_size.mp (by omega)
  have hu1 : (u : ℝ)*4 ≤ b := by
    exact_mod_cast (show u*4 ≤ b by dsimp [u]; omega)
  have hu2 : (b : ℝ) ≤ (u : ℝ)*4+3 := by
    exact_mod_cast (show b ≤ u*4+3 by dsimp [u]; omega)
  have hv1 : (v : ℝ)*2 ≤ b := by
    exact_mod_cast (show v*2 ≤ b by dsimp [v]; omega)
  have hv2 : (b : ℝ) ≤ (v : ℝ)*2+1 := by
    exact_mod_cast (show b ≤ v*2+1 by dsimp [v]; omega)
  have hu : t/16 ≤ (u : ℝ) := by linarith
  have huv : t/16+(u : ℝ)+1 ≤ v := by linarith
  have hvq : t/16+(v : ℝ)+3 ≤ (b : ℝ)-1 := by linarith
  have hUR : (U : ℝ) = (2 : ℝ)^(u : ℝ) := by
    rw [Real.rpow_natCast]
    norm_cast
  have hBR : (B : ℝ) = (2 : ℝ)^(v : ℝ) := by
    rw [Real.rpow_natCast]
    norm_cast
  have hTwo : (1 : ℝ) < 2 := by norm_num
  have h1 : (2 : ℝ)^(t/16) ≤ U := by
    rw [hUR]
    exact (Real.rpow_le_rpow_left_iff hTwo).mpr hu
  have h2 : (2 : ℝ)^(t/16) * U ≤ (B : ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ = (2 : ℝ)^(t/16+(u : ℝ)+1) := by
        rw [hUR, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      _ ≤ _ := by rw [hBR]; exact (Real.rpow_le_rpow_left_iff hTwo).mpr huv
  have hP : 1 ≤ (2 : ℝ)^(t/16) := Real.one_le_rpow hTwo.le (by linarith)
  have h3 : (U : ℝ) ≤ (B : ℝ)/2 :=
    (le_mul_of_one_le_left (Nat.cast_nonneg U) hP).trans h2
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by
    rw [hBR]
    exact Real.one_le_rpow hTwo.le (Nat.cast_nonneg _)
  have h4 : (2 : ℝ)^(t/16)*(4*(B : ℝ)+2) ≤ q := by
    calc
      _ ≤ (2 : ℝ)^(t/16)*((B : ℝ)*8) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 : ℝ)^(t/16+(v : ℝ)+3) := by
        rw [hBR, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
        ring
      _ ≤ (2 : ℝ)^((b : ℝ)-1) := (Real.rpow_le_rpow_left_iff hTwo).mpr hvq
      _ ≤ q := by
        have hbs : ((b-1 : ℕ) : ℝ) = (b : ℝ)-1 := by norm_cast
        rw [← hbs, Real.rpow_natCast]
        exact_mod_cast hqSize
  have hBgt : 0 < B := by dsimp [B]; positivity
  have h5 : 4*B+3 < q := by
    have hvb : v+3 ≤ b-1 := by
      dsimp [v]
      have hb' : 64 ≤ b := by exact_mod_cast (show (64:ℝ) ≤ b by linarith)
      omega
    calc
      _ < B*8 := by omega
      _ = 2^(v+3) := by dsimp [B]; rw [pow_add]; norm_num
      _ ≤ _ := (Nat.pow_le_pow_right (by decide) hvb).trans hqSize
  exact ⟨h1,h2,h3,h4,h5⟩

end PPSLattice
end PPSModulusMargins

section PPSPairedNoiseBudget
set_option autoImplicit false

namespace PPSLattice

private theorem sqrt_natCast_le (m : ℕ) : Real.sqrt (m : ℝ) ≤ m := by
  by_cases hm : m = 0
  · simp [hm]
  · have h : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.pos_of_ne_zero hm)
    have hp : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    apply (Real.sqrt_le_left hp).2
    nlinarith

private theorem sqrt_smul_le (m χ : ℕ) : (m*χ^2).sqrt ≤ m*χ := by
  have h : m ≤ m^2 := by
    cases m with
    | zero => simp
    | succ m =>
      rw [pow_two]
      exact (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ (Nat.succ_pos _))
  have ht : m*χ^2 ≤ (m*χ)^2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ h
  exact (Nat.sqrt_le_sqrt ht).trans_eq (by simpa only [pow_two] using Nat.sqrt_eq (m*χ))

/-- Turn uniform polynomial-factor domination into the exact smudging,
correctness, finite noise, and strict guard inequalities. -/
theorem pairedNoise_margins (a c k n lam ell σ q d : ℕ) (t : ℝ)
    (hLam : lam ≤ n) (hEll : ell ≤ n)
    (hσ : σ ≤ (n+2)^a) (hq : q.size ≤ (n+2)^a) (hD : d ≤ 1+4*ell)
    (ht : 64 ≤ t) (hqt : (2 : ℝ)^t ≤ q)
    (hPow : ((n : ℝ)+2)^parameterNoiseExponent a c k ell ≤ (2 : ℝ)^(t/16)) :
    let m := n*Nat.clog 2 q
    let chit : ℕ := 2^(q.size/4)
    let B : ℕ := 2^(q.size/2)
    (lam : ℝ)^k * (σ : ℝ) * (max 1 ell : ℕ) * Real.sqrt m * (m : ℝ)^(c*(d+1)) ≤ chit ∧
    (lam : ℝ)^k * lam * (4*(B : ℝ)+2) ≤ q ∧
    (m*chit^2).sqrt + ell*m*m*(2*σ^2+lam)*m^(c*(d+1)) ≤ B ∧
    4*B+3 < q := by
  let m := n*Nat.clog 2 q
  let chit : ℕ := 2^(q.size/4)
  let B : ℕ := 2^(q.size/2)
  let ex := parameterNoiseExponent a c k ell
  let E := (n+2)^ex
  let EM := (2 : ℝ)^(t/16)
  have hE : (E : ℝ) ≤ EM := by simpa [E,ex,EM] using hPow
  obtain ⟨hm,hs,hf,hL⟩ := rawNoise_under_depth a c k n lam ell σ q d hLam hEll hσ hq hD
  obtain ⟨hU,hMul,hHalf,hCorrect,hGuard⟩ := modulus_margins ht hqt
  change (lam : ℝ)^k * (σ : ℝ) * (max 1 ell : ℕ) * Real.sqrt m * (m : ℝ)^(c*(d+1)) ≤ chit ∧
    (lam : ℝ)^k * lam * (4*(B : ℝ)+2) ≤ q ∧
    (m*chit^2).sqrt + ell*m*m*(2*σ^2+lam)*m^(c*(d+1)) ≤ B ∧ 4*B+3 < q
  refine ⟨?_,?_,?_,hGuard⟩
  · calc
      _ ≤ (lam : ℝ)^k * (σ : ℝ) * (max 1 ell : ℕ) * m * (m : ℝ)^(c*(d+1)) := by
        gcongr
        exact sqrt_natCast_le m
      _ ≤ (E : ℝ) := by exact_mod_cast hs
      _ ≤ chit := hE.trans hU
  · have hL' : (lam : ℝ)^(k+1) ≤ EM := (by exact_mod_cast hL : (lam : ℝ)^(k+1) ≤ E).trans hE
    rw [← pow_succ]
    exact (mul_le_mul_of_nonneg_right hL' (by positivity)).trans hCorrect
  · have hM : (m : ℝ) ≤ EM := (by exact_mod_cast hm : (m : ℝ) ≤ E).trans hE
    have hF : ((ell*m*m*(2*σ^2+lam)*m^(c*(d+1)) : ℕ) : ℝ) ≤ (B : ℝ)/2 :=
      (by exact_mod_cast hf : ((ell*m*m*(2*σ^2+lam)*m^(c*(d+1)) : ℕ) : ℝ) ≤ E).trans (hE.trans (hU.trans hHalf))
    have hSm : ((m*chit^2).sqrt : ℝ) ≤ (B : ℝ)/2 := by
      calc
        _ ≤ (m : ℝ)*chit := by exact_mod_cast sqrt_smul_le m chit
        _ ≤ _ := (mul_le_mul_of_nonneg_right hM (by positivity)).trans hMul
    exact_mod_cast (show ((m*chit^2).sqrt : ℝ) + ((ell*m*m*(2*σ^2+lam)*m^(c*(d+1)) : ℕ) : ℝ) ≤ B by linarith)

end PPSLattice
end PPSPairedNoiseBudget

section PPSParameterGrowth
set_option autoImplicit false

namespace PPSLattice

open Filter
open scoped Topology

private theorem eventually_log_add_two_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ)+2) ≤ (n : ℝ)^δ := by
  have hsmall := (isLittleO_log_rpow_atTop hδ).bound (show 0 < (1/2 : ℝ) by norm_num)
  have hNat := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hsmall
  filter_upwards [hNat,eventually_ge_atTop (3 : ℕ)] with n h hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 1 ≤ (n : ℝ) := by linarith
  have h₀ : 0 < (n : ℝ) := by linarith
  change ‖Real.log (n : ℝ)‖ ≤ 1/2*‖(n : ℝ)^δ‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h₁),
    abs_of_nonneg (Real.rpow_nonneg h₀.le _)] at h
  have hLog := Real.log_le_log (show 0 < (n : ℝ)+2 by positivity) (show (n : ℝ)+2 ≤ (n : ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hLog
  norm_num at hLog
  linarith

/-- A fixed polynomial base with an exponent linear in a short coordinate
is dominated by a fixed small fraction of the LWE stretched-exponential
modulus, uniformly in that coordinate. -/
theorem eventually_short_power_small {ε : ℝ} (hε : 0 < ε) (A B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, (L : ℝ) ≤ (n : ℝ)^(ε/4) →
      ((n : ℝ)+2)^(A+B*L) ≤ (2 : ℝ)^((n : ℝ)^ε/16) := by
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hμ : 0 < 2*δ := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg := ((tendsto_rpow_atTop hμ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop ((16:ℝ)*(A+B : ℕ)/Real.log 2))
  filter_upwards [eventually_log_add_two_le_rpow hδ, hg,eventually_ge_atTop (1 : ℕ)] with n hl hg hn L hL
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < (n : ℝ) := by linarith
  let z : ℝ := (n : ℝ)^δ
  have hz1 : 1 ≤ z := Real.one_le_rpow h1 hδ.le
  have hz0 : 0 ≤ z := hz1.trans' (by norm_num)
  have hlog0 : 0 ≤ Real.log ((n : ℝ)+2) := Real.log_nonneg (by linarith)
  have hExp : ((A+B*L : ℕ) : ℝ) ≤ ((A+B : ℕ) : ℝ)*z := by
    push_cast
    exact (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg A) hz1)
      (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg B))).trans (by rw [add_mul])
  have hLevel : ((A+B : ℕ) : ℝ)*16 ≤ Real.log 2 * z^2 := by
    change ((16:ℝ)*(A+B : ℕ)/Real.log 2) ≤ (n : ℝ)^(2*δ) at hg
    rw [← show z^2 = (n : ℝ)^(2*δ) by
      dsimp [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
      congr 1
      ring] at hg
    have hh := (div_le_iff₀ hlog).mp hg
    simpa [mul_comm] using hh
  have hnPow : (n : ℝ)^ε = (z^2)^2 := by
    calc
      _ = (n : ℝ)^(δ*2*2) := by congr 1; dsimp [δ]; ring
      _ = _ := by rw [Real.rpow_mul h0.le, Real.rpow_mul h0.le, Real.rpow_two, Real.rpow_two]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ)+2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ z*((A+B : ℕ) : ℝ)*z := by
      rw [mul_assoc]
      exact mul_le_mul hl hExp (by positivity) hz0
    _ = ((A+B : ℕ) : ℝ)*z^2 := by ring
    _ ≤ Real.log 2*((n : ℝ)^ε/16) := by
      rw [hnPow]
      have hh := mul_le_mul_of_nonneg_right hLevel (show 0 ≤ z^2/16 by positivity)
      nlinarith

private theorem nat_lt_two_self (n : ℕ) : n < 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < (2 : ℕ)^n := by positivity
    rw [pow_succ]
    omega

/-- A single choice of paired exponent makes every dimension exceed a fixed
threshold and keeps both original indices at most a prescribed small power
of the LWE dimension. -/
theorem exists_pairedDimension_growth {δ : ℝ} (hδ : 0 < δ) (threshold : ℕ) :
    ∃ a : ℕ, ∀ lam L : ℕ,
      threshold ≤ pairedDimension a lam L ∧
      (lam : ℝ) ≤ (pairedDimension a lam L : ℝ)^δ ∧
      (L : ℝ) ≤ (pairedDimension a lam L : ℝ)^δ := by
  obtain ⟨b,hb⟩ := exists_nat_ge (1/δ)
  let a := max threshold b
  have haThreshold : threshold ≤ a := le_max_left _ _
  have haBound : b ≤ a := le_max_right _ _
  have ht : a ≤ (2 : ℕ)^a := (nat_lt_two_self a).le
  have hta : (b : ℝ) ≤ ((2^a : ℕ) : ℝ) := by exact_mod_cast haBound.trans ht
  have he : (1 : ℝ) ≤ ((2^a : ℕ) : ℝ)*δ :=
    (div_le_iff₀ hδ).mp (hb.trans hta)
  refine ⟨a,fun lam L => ?_⟩
  let x := Nat.pair lam L+2
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by dsimp [x]; omega)
  have hxPow : (x : ℝ) ≤ ((x^(2^a) : ℕ) : ℝ)^δ := by
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    simpa using Real.rpow_le_rpow_of_exponent_le hx he
  have hl : lam ≤ x := (Nat.left_le_pair lam L).trans (by dsimp [x]; omega)
  have hw : L ≤ x := (Nat.right_le_pair lam L).trans (by dsimp [x]; omega)
  have hN : threshold ≤ x^(2^a) := by
    calc
      _ ≤ a := haThreshold
      _ ≤ 2^a := ht
      _ ≤ 2^(2^a) := Nat.pow_le_pow_right (by decide) ht
      _ ≤ _ := Nat.pow_le_pow_left (by dsimp [x]; omega) _
  exact ⟨hN,(show (lam : ℝ) ≤ x by exact_mod_cast hl).trans hxPow,
    (show (L : ℝ) ≤ x by exact_mod_cast hw).trans hxPow⟩

end PPSLattice
end PPSParameterGrowth

section PPSPairedParamsValid
set_option autoImplicit false

namespace PPSLattice

open Filter
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

private theorem q_ge_stretched {ε : ℝ} {q χ : ℕ → ℕ} (hreg : LWERegime ε q χ) (n : ℕ) :
    (2 : ℝ)^((n : ℝ)^ε) ≤ q n := by
  have hC : (1 : ℝ) ≤ χ n := by exact_mod_cast (hreg.2.1 n)
  have hCp : (0 : ℝ) < χ n := by linarith
  calc
    _ ≤ (q n : ℝ)/(χ n : ℝ) := hreg.2.2.2.1 n
    _ ≤ _ := (div_le_iff₀ hCp).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (q n)))

private theorem eventual_stretched_large {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (64 : ℝ) ≤ (n : ℝ)^ε :=
  ((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop _)

/-- The paired LWE family supplies published valid parameters, the adaptive
chosen-size LWE assumption, and the strict finite-sampler noise bounds. -/
theorem pairedParams_valid_hard_finite_from_depth_and_transport
    (hDepth : ∀ N : ℕ, dmax N ≤ 1+4*Nat.clog 2 N)
    (hTransport : ∀ (q χ : ℕ → ℕ) (P : PPSLattice.Params) (a : ℕ)
    (hn : ∀ lam N, 1 ≤ N → P.n lam N = (Nat.pair lam (Nat.clog 2 N)+2)^(2^a))
    (hq : ∀ lam N, 1 ≤ N → P.q lam N = q (P.n lam N))
    (hχ : ∀ lam N, 1 ≤ N → P.chi lam N = χ (P.n lam N))
    (hPrime : ∀ n, (q n).Prime)
    (hqCode : PPSLattice.PolyTimeOn QAlgorithms.Complexity.encNat (fun n => PPSLattice.encBin (q n)))
    (hLWE : PPSLattice.LWEHard q χ), PPSLattice.LWEHardFor P)
    (hConvert : ∀ {f : Str → Str}, PolyTimeComputable f → Poly f)
    (ε : ℝ) (q χ : ℕ → ℕ) (hε : 0 < ε) (hreg : LWERegime ε q χ)
    (hLWE : LWEHard q χ) (c : ℕ) :
    ∃ a : ℕ, let P := pairedParams q χ a
      P.Valid c ∧ LWEHardFor P ∧
      (∀ k : ℕ, ∃ lam0 : ℕ, ∀ lam ≥ lam0, ∀ N ≥ 1,
        (lam : ℝ)^k * P.chi lam N * (max 1 (Nat.clog 2 N) : ℕ) * Real.sqrt (P.m lam N) *
          (P.m lam N : ℝ)^(c*(dmax N+1)) ≤ P.chit lam N) ∧
      ∀ lam N, 1 ≤ N →
        (P.m lam N * (P.chit lam N)^2).sqrt +
          Nat.clog 2 N * P.m lam N * P.m lam N * (2*(P.chi lam N)^2+lam) *
            (P.m lam N)^(c*(dmax N+1)) ≤ P.B lam N ∧
        4*P.B lam N+3 < P.q lam N := by
  have hPrime := hreg.1
  have hPos := hreg.2.1
  have hQcode := hreg.2.2.2.2.1
  have hCcode := hreg.2.2.2.2.2
  obtain ⟨b,hb⟩ := hreg.2.2.1
  have hQcodeImpl := hQcode
  obtain ⟨qCode,hQ,hQeq⟩ := hQcodeImpl
  obtain ⟨e,he⟩ := modulusBitLength_coarse q qCode (hConvert hQ) hQeq
  let s := max b e
  have hB (n : ℕ) : χ n ≤ (n+2)^s := (hb n).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hE (n : ℕ) : (q n).size ≤ (n+2)^s := (he n).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hSmallPow (k : ℕ) : ∃ K : ℕ, ∀ (n : ℕ), n ≥ K → ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (n : ℝ)^δ →
      ((n : ℝ)+2)^parameterNoiseExponent s c k ℓ ≤ (2 : ℝ)^((n : ℝ)^ε/16) :=
    eventually_atTop.mp (eventually_short_power_small hε
      (k+5*s+10+2*((s+1)*c)) (4*((s+1)*c)))
  obtain ⟨K₀,hK₀⟩ := hSmallPow 0
  obtain ⟨K₁,hK₁⟩ := eventually_atTop.mp (eventual_stretched_large hε)
  obtain ⟨a,ha⟩ := exists_pairedDimension_growth hδ (max K₀ K₁)
  let P := pairedParams q χ a
  have hMargins (k lam N : ℕ) (hSmall :
      ((P.n lam N : ℝ)+2)^parameterNoiseExponent s c k (Nat.clog 2 N) ≤
        (2 : ℝ)^((P.n lam N : ℝ)^ε/16)) :
      (lam : ℝ)^k * P.chi lam N * (max 1 (Nat.clog 2 N) : ℕ) * Real.sqrt (P.m lam N) *
        (P.m lam N : ℝ)^(c*(dmax N+1)) ≤ P.chit lam N ∧
      (lam : ℝ)^k * lam * (4*(P.B lam N : ℝ)+2) ≤ P.q lam N ∧
      (P.m lam N * (P.chit lam N)^2).sqrt +
        Nat.clog 2 N * P.m lam N * P.m lam N * (2*(P.chi lam N)^2+lam) *
          (P.m lam N)^(c*(dmax N+1)) ≤ P.B lam N ∧
      4*P.B lam N+3 < P.q lam N := by
    let n := pairedDimension a lam (Nat.clog 2 N)
    have hn : P.n lam N = n := rfl
    have hnB : max K₀ K₁ ≤ n := (ha lam (Nat.clog 2 N)).1
    have hL : Nat.clog 2 N ≤ n := by
      unfold n pairedDimension
      calc
        _ ≤ Nat.pair lam (Nat.clog 2 N)+2 := (Nat.right_le_pair lam (Nat.clog 2 N)).trans (by omega)
        _ = (Nat.pair lam (Nat.clog 2 N)+2)^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by decide))
    have hT := hK₁ n ((le_max_right _ _).trans hnB)
    have h := pairedNoise_margins s c k n lam (Nat.clog 2 N) (χ n) (q n) (dmax N) ((n : ℝ)^ε)
       (pairedDimension_ge a lam (Nat.clog 2 N)) hL (hB n) (hE n)
       (hDepth N) hT (q_ge_stretched hreg n) (by simpa only [hn] using hSmall)
    exact h
  have hSet (k : ℕ) : ∃ K, ∀ lam ≥ K, ∀ N : ℕ,
      ((P.n lam N : ℝ)+2)^parameterNoiseExponent s c k (Nat.clog 2 N) ≤
        (2 : ℝ)^((P.n lam N : ℝ)^ε/16) := by
    obtain ⟨K,hK⟩ := hSmallPow k
    exact ⟨K,fun lam hlam N =>
      hK _ (hlam.trans (pairedDimension_ge a lam (Nat.clog 2 N))) _ (ha lam (Nat.clog 2 N)).2.2⟩
  have hPvalid : P.Valid c := by
    refine ⟨?_,?_,pairedParams_codes hConvert q χ a hQcode hCcode,?_,?_⟩
    · intro lam N _
      exact ⟨hPrime _, pairedDimension_pos a lam (Nat.clog 2 N), hPos _⟩
    · let u := max (2*2^a) s
      refine ⟨u,fun lam N _ => ?_⟩
      exact ⟨(pairedDimension_upper a lam (Nat.clog 2 N)).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _)),
        (hB _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))⟩
    · intro k
      obtain ⟨K,hK⟩ := hSet k
      refine ⟨K,fun lam hlam N _ => ?_⟩
      have hStrong := (hMargins k lam N (hK lam hlam N)).1
      refine le_trans ?_ hStrong
      gcongr
      exact le_max_right _ _
    · intro k
      obtain ⟨K,hK⟩ := hSet k
      exact ⟨K,fun lam hlam N _ => (hMargins k lam N (hK lam hlam N)).2.1⟩
  refine ⟨a,hPvalid,?_,?_,?_⟩
  · exact hTransport q χ P a
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hPrime hQcode hLWE
  · intro k
    obtain ⟨K,hK⟩ := hSet k
    exact ⟨K,fun lam hlam N _ => (hMargins k lam N (hK lam hlam N)).1⟩
  · intro lam N _
    have h := ha lam (Nat.clog 2 N)
    exact (hMargins 0 lam N (hK₀ _ ((le_max_left _ _).trans h.1) _ h.2.2)).2.2

end PPSLattice
end PPSPairedParamsValid

theorem solution (ε : ℝ) (q χ : ℕ → ℕ) (hε : 0 < ε) (hreg : PPSLattice.LWERegime ε q χ)
    (hLWE : PPSLattice.LWEHard q χ) (c : ℕ) :
    ∃ P : PPSLattice.Params, P.Valid c ∧ PPSLattice.LWEHardFor P ∧
      (∀ k : ℕ, ∃ lam0 : ℕ, ∀ lam ≥ lam0, ∀ N ≥ 1,
        (lam : ℝ)^k * P.chi lam N * (max 1 (Nat.clog 2 N) : ℕ) * Real.sqrt (P.m lam N) *
          (P.m lam N : ℝ)^(c*(PPSLattice.dmax N+1)) ≤ P.chit lam N) ∧
      ∀ lam N, 1 ≤ N →
        (P.m lam N * (P.chit lam N)^2).sqrt +
          Nat.clog 2 N * P.m lam N * P.m lam N * (2*(P.chi lam N)^2+lam) *
            (P.m lam N)^(c*(PPSLattice.dmax N+1)) ≤ P.B lam N ∧
        4*P.B lam N+3 < P.q lam N := by
  obtain ⟨a, ha⟩ := PPSLattice.pairedParams_valid_hard_finite_from_depth_and_transport
    PPSLattice.dmax_le_one_add_four_clog PPSLattice.lweHardFor_of_paired_dimensions
    (fun h => PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable h) ε q χ hε hreg hLWE c
  exact ⟨PPSLattice.pairedParams q χ a,ha⟩
