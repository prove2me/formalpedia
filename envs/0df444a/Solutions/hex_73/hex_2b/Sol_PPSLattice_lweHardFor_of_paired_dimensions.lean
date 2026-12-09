-- Prove2me | solution 1 for PPSLattice.lweHardFor_of_paired_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:21:10.906038+00:00
-- url     : https://prove2.me/submissions/a8bb8172-3c09-498a-90ef-6669b719ac35

import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Definitions.hex_8f.hex_25.Def_PPSLattice_lweSample
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Definitions.hex_91.hex_2f.Def_RestrictedDec_Adversary
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_a4.hex_ba.Def_PPSLattice_encMat
import Mathlib.Data.Nat.Pairing
import Definitions.hex_5a.hex_3c.Def_PPSLattice_LWEHardFor
import Mathlib.Data.Fin.Tuple.Take
import Mathlib
import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard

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
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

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

theorem evalSamples_polyTime (p : ℕ[X]) :
    PolyTimeOn encNat (fun n => encNat (p.eval n)) := by
  let f (w : Str) := encNat (List.replicate (p.eval (w.drop 1).length) false).length
  have hf := Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly
    (Poly.comp (poly_falseClock_eval p)
      (dropBits_poly Poly.identity (Automatic.Poly.const 1)))
  refine ⟨f,⟨((BooleanLists.packProgram.comp hf.program).comp BooleanLists.unpackProgram).stock⟩,?_⟩
  intro n
  have he : ((encNat n).drop 1).length = n := by simp [encNat]
  simp only [f,List.length_replicate,he]

end PPSLattice
end LWEHardForReactive

section LWESqrt
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

@[local fun_prop] private theorem poly_nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) :=
  ⟨PolyProgram.natDiv⟩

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
end LWESqrt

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

def repeatedSqrt : ℕ → ℕ → ℕ
  | 0, n => n
  | a+1, n => repeatedSqrt a n.sqrt

theorem repeatedSqrt_pow (a n : ℕ) : repeatedSqrt a (n^(2^a)) = n := by
  induction a with
  | zero => simp [repeatedSqrt]
  | succ a ih =>
    rw [repeatedSqrt, pow_succ, pow_mul, pow_two, Nat.sqrt_eq, ih]

theorem repeatedSqrt_le (a n : ℕ) : repeatedSqrt a n ≤ n := by
  induction a generalizing n with
  | zero => rfl
  | succ a ih => exact (ih _).trans (Nat.sqrt_le_self _)

def pairedDimensionDecode (a n : ℕ) : ℕ × ℕ := Nat.unpair (repeatedSqrt a n-2)

theorem pairedDimension_decode (a lam width : ℕ) :
    pairedDimensionDecode a (pairedDimension a lam width) = (lam,width) := by
  simp [pairedDimensionDecode, pairedDimension, repeatedSqrt_pow]

theorem pairedDimensionDecode_fst_le (a n : ℕ) : (pairedDimensionDecode a n).1 ≤ n :=
  (Nat.unpair_left_le _).trans ((Nat.sub_le _ _).trans (repeatedSqrt_le a n))

theorem pairedDimension_poly (a : ℕ) : Poly (fun p : ℕ × ℕ => pairedDimension a p.1 p.2) := by
  have hp : Poly (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := by unfold Nat.pair; fun_prop
  have hpow := poly_eval_polynomial ((X+C (2:ℕ))^ (2^a))
  exact Poly.comp (by simpa using hpow : Poly fun x : ℕ => (x+2)^(2^a)) hp

theorem pairedDimensionDecode_poly (a : ℕ) : Poly (pairedDimensionDecode a) := by
  have hRoot (a' : ℕ) : Poly (repeatedSqrt a') := by
    induction a' with
    | zero => exact Poly.identity
    | succ a ih => exact Poly.comp (f:=repeatedSqrt a) ih FiniteCoins.poly_nat_sqrt
  have hUnpair : Poly Nat.unpair := by
    have hDelta := Poly.comp (f := fun p : ℕ × ℕ => p.1-p.2*p.2) (by fun_prop)
      (Poly.pair Poly.identity FiniteCoins.poly_nat_sqrt)
    have hlt := Poly.nat_lt_comp hDelta FiniteCoins.poly_nat_sqrt
    have hleft := Poly.pair hDelta FiniteCoins.poly_nat_sqrt
    have hright := Poly.pair FiniteCoins.poly_nat_sqrt
      (Poly.comp (f := fun p : ℕ × ℕ => p.1-p.2) Poly.nat_sub
        (Poly.pair hDelta FiniteCoins.poly_nat_sqrt))
    exact Poly.ite_prop hlt hleft hright
  exact Poly.comp (f := Nat.unpair) hUnpair
    (Poly.comp (f := fun x : ℕ => x-2) (by fun_prop) (hRoot a))

end PPSLattice
end LWEHardForPairing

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

section LWEHardForBins
set_option autoImplicit false

namespace BeyondDS

open QAlgorithms.Complexity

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

end BeyondDS

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open scoped ENNReal BigOperators

theorem decBin_eq_wordValue (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    change Nat.bit a (decBin as) = a.toNat+2*Word.value as
    rw [ih]
    cases a <;> simp [Nat.bit, Nat.add_comm]

theorem chosenSizeWidth_le (D : RestrictedDec.Adversary) (lam : ℕ)
    {r : Str × Str} (hr : r ∈ (D.activate lam [] (BeyondDS.tup [])).support) :
    Nat.clog 2 (decBin ((BeyondDS.untup r.2).getD 0 [])) ≤ D.p.eval lam := by
  have hm : r.2.length ≤ D.p.eval lam := by
    unfold RestrictedDec.Adversary.activate at hr
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact List.length_take_le _ _
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [decBin_eq_wordValue]
  exact (Word.value_lt _).le.trans
    (Nat.pow_le_pow_right (by decide) ((BeyondDS.firstField_length_le _).trans hm))

/-- The original two-stage experiment restricted to one recipient-count width.
Other widths get a fixed rejecting reply. -/
noncomputable def lweForBinPMF (P : Params) (m' : ℕ → ℕ → ℕ) (D : RestrictedDec.Adversary)
    (lam width : ℕ) (real : Bool) : PMF Bool :=
  (D.activate lam [] (BeyondDS.tup [])).bind fun r0 =>
    let N := decBin ((BeyondDS.untup r0.2).getD 0 [])
    if 1 ≤ N ∧ Nat.clog 2 N = width then
      (lweSample (P.q lam N) (P.n lam N) (m' lam N) (P.chi lam N) real).bind fun ab =>
        (D.activate lam r0.1 (lweWire (P.q lam N) ab)).map fun r => r.2.headD false
    else PMF.pure false

noncomputable def lweForBinProb (P : Params) (m' : ℕ → ℕ → ℕ) (D : RestrictedDec.Adversary)
    (lam width : ℕ) (real : Bool) : ℝ :=
  (lweForBinPMF P m' D lam width real true).toReal

/-- The original game probability is the sum of its width-bin probabilities.
A valid first move can reach at most one bin per bit of the capped move. -/
theorem lweForProb_sum_bins (P : Params) (m' : ℕ → ℕ → ℕ) (D : RestrictedDec.Adversary)
    (lam : ℕ) (real : Bool) :
    lweForProb P m' D lam real =
      ∑ width ∈ Finset.range (D.p.eval lam+1), lweForBinProb P m' D lam width real := by
  let s := Finset.range (D.p.eval lam+1)
  let p := D.activate lam [] (BeyondDS.tup [])
  let K (r0 : Str × Str) (N : ℕ) :=
    (lweSample (P.q lam N) (P.n lam N) (m' lam N) (P.chi lam N) real).bind fun ab =>
      (D.activate lam r0.1 (lweWire (P.q lam N) ab)).map fun r => r.2.headD false
  let NatChoice (r0 : Str × Str) := decBin ((BeyondDS.untup r0.2).getD 0 [])
  let A (r0 : Str × Str) := if 1 ≤ NatChoice r0 then K r0 (NatChoice r0) else PMF.pure false
  let B (j : ℕ) (r0 : Str × Str) :=
    if 1 ≤ NatChoice r0 ∧ Nat.clog 2 (NatChoice r0) = j then K r0 (NatChoice r0) else PMF.pure false
  change ((p.bind A) true).toReal = ∑ j ∈ s, ((p.bind (B j)) true).toReal
  rw [← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ _)]
  apply congrArg ENNReal.toReal
  simp only [PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr
  intro r0
  by_cases hr : r0 ∈ p.support
  · by_cases hn : 1 ≤ NatChoice r0
    · let j := Nat.clog 2 (NatChoice r0)
      have hj : j ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le (chosenSizeWidth_le D lam hr))
      rw [Finset.sum_eq_single_of_mem j hj]
      · simp [A,B,hn,j]
      · intro i hi hne
        have hne' : Nat.clog 2 (NatChoice r0) ≠ i := fun h => hne h.symm
        simp [B,hn,hne']
    · simp [A,B,hn]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hr]
    simp

end PPSLattice
end LWEHardForBins

section LWEChallengePrefix
set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

/-- Restrict a vector to the indicated prefix of its coordinates. -/
def vecPrefix {α : Type} {m M : ℕ} (h : m ≤ M) (x : Fin M → α) : Fin m → α :=
  fun j => x (Fin.castLE h j)

theorem iidVec_prefix {α : Type} (p : PMF α) {m M : ℕ} (h : m ≤ M) :
    (iidVec p M).map (vecPrefix h) = iidVec p m := by
  induction m generalizing M with
  | zero =>
    have he : vecPrefix h = Function.const (Fin M → α) Fin.elim0 := by
      funext v j
      exact Fin.elim0 j
    rw [he, PMF.map_const]
    rfl
  | succ m ih =>
    cases M with
    | zero => omega
    | succ M =>
      rw [iidVec, iidVec, PMF.map_bind]
      congr 1
      funext a
      rw [PMF.map_comp]
      have h' : m ≤ M := Nat.le_of_succ_le_succ h
      have he : (vecPrefix h : (Fin (M+1) → α) → Fin (m+1) → α) ∘ Fin.cons a =
          Fin.cons a ∘ (vecPrefix h' : (Fin M → α) → Fin m → α) := by
        funext v j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [vecPrefix]
        · simp [vecPrefix, Fin.castLE_succ]
      rw [he, ← PMF.map_comp, ih h']

theorem iidVec_map_each {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) :
    (iidVec p n).map (fun xs i => f (xs i)) = iidVec (p.map f) n := by
  induction n with
  | zero =>
    rw [iidVec, iidVec, PMF.pure_map]
    congr 1
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    rw [iidVec, iidVec, PMF.map_bind, PMF.bind_map]
    congr 1
    funext a
    rw [PMF.map_comp]
    have he : ((fun xs : Fin (n+1) → α => fun i => f (xs i)) ∘ Fin.cons a) =
        Fin.cons (f a) ∘ (fun xs : Fin n → α => fun i => f (xs i)) := by
      funext v j
      exact Fin.cases rfl (fun _ => rfl) j
    rw [he, ← PMF.map_comp, ih]
    rfl

def matColPrefix {α : Type} {n m M : ℕ} (h : m ≤ M)
    (A : Matrix (Fin n) (Fin M) α) : Matrix (Fin n) (Fin m) α :=
  Matrix.of fun i => vecPrefix h (A i)

theorem uniformMat_colPrefix (q n m M : ℕ) (h : m ≤ M) :
    (uniformMat q n M).map (matColPrefix h) = uniformMat q n m := by
  unfold uniformMat
  rw [PMF.map_comp]
  have he : (matColPrefix h : Matrix (Fin n) (Fin M) (ZMod q) → Matrix (Fin n) (Fin m) (ZMod q)) ∘ Matrix.of =
      Matrix.of ∘ (fun A : Fin n → Fin M → ZMod q => fun i => vecPrefix h (A i)) := rfl
  rw [he, ← PMF.map_comp, iidVec_map_each, iidVec_prefix]

def lweColPrefix {q n m M : ℕ} (h : m ≤ M)
    (x : Matrix (Fin n) (Fin M) (ZMod q) × (Fin M → ZMod q)) :
      Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q) :=
  (matColPrefix h x.1, vecPrefix h x.2)

/-- Either LWE experiment with more sample columns has the exact smaller
experiment as the marginal on its leading columns. The secret remains shared. -/
theorem lweSample_colPrefix (q n m M : ℕ) (χ : ℝ) (real : Bool) (h : m ≤ M) :
    (lweSample q n M χ real).map (lweColPrefix h) = lweSample q n m χ real := by
  unfold lweSample
  rw [← uniformMat_colPrefix q n m M h, PMF.map_bind, PMF.bind_map]
  congr 1
  funext A
  cases real with
  | false =>
    simp only [Bool.false_eq_true, if_false, Function.comp_def, PMF.map_comp, lweColPrefix]
    rw [show (fun b : Fin M → ZMod q => (matColPrefix h A,vecPrefix h b)) =
      (fun b => (matColPrefix h A,b)) ∘ vecPrefix h from rfl, ← PMF.map_comp, iidVec_prefix]
  | true =>
    simp only [if_true, Function.comp_def, PMF.map_comp, PMF.map_bind, lweColPrefix]
    congr 1
    funext s
    have he :
        (fun e : Fin M → ZMod q => (matColPrefix h A, vecPrefix h (fun j => (∑ i, s i * A i j)+e j))) =
          (fun e => (matColPrefix h A, fun j => (∑ i, s i * matColPrefix h A i j)+e j)) ∘ vecPrefix h := rfl
    rw [he, ← PMF.map_comp, iidVec_prefix]

end PPSLattice
end LWEChallengePrefix

section LWEWirePrefix
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

/-- Trim the decoded rows to the first requested sample columns, then repack
with the same modulus-dependent bit width. -/
def trimEncodedMatrix (r : MatrixResidueCodec.Request × ℕ) : Str :=
  MatrixResidueCodec.encode (r.1.1, (MatrixResidueCodec.decode r.1).map (List.take r.2))

theorem trimEncodedMatrix_poly : Poly trimEncodedMatrix := by
  let cut (x : (MatrixResidueCodec.Request × ℕ) × List ℕ) := x.2.take x.1.2
  have hc : Poly cut :=
    Poly.comp (f := fun z : List ℕ × ℕ => z.1.take z.2) ⟨PolyProgram.listTake enc 0⟩
      (g := fun x : (MatrixResidueCodec.Request × ℕ) × List ℕ => (x.2,x.1.2)) (by fun_prop)
  have hd := Poly.comp (f := MatrixResidueCodec.decode) MatrixResidueCodec.poly_decode
    (Poly.fst (α:=MatrixResidueCodec.Request) (β:=ℕ))
  have hr := Poly.list_map (f := fun (a : MatrixResidueCodec.Request × ℕ) (row : List ℕ) => row.take a.2) hc hd
  exact Poly.comp (f := MatrixResidueCodec.encode) MatrixResidueCodec.poly_encode
    (Poly.pair (by fun_prop) hr)

theorem trimEncodedMatrix_exact {q n m M : ℕ} [NeZero q]
    (A : Matrix (Fin n) (Fin M) (ZMod q)) (h : m ≤ M) (rs cs : Str)
    (hr : rs.length = n) (hc : cs.length = M) :
    trimEncodedMatrix ((q,rs,cs,encMat q A),m) = encMat q (matColPrefix h A) := by
  unfold trimEncodedMatrix
  rw [MatrixResidueCodec.decode_matrix _ _ _ hr hc, ← MatrixResidueCodec.encode_matrix (matColPrefix h A)]
  congr 2
  simp only [List.map_ofFn, Function.comp_def]
  congr 1
  funext i
  exact (Fin.ofFn_take_eq_take_ofFn h (fun j => (A i j).val)).symm

private theorem encMat_oneRow {q m : ℕ} (v : Fin m → ZMod q) :
    encMat q (Matrix.of (fun _ : Fin 1 => v)) = encVec q v := by
  simp only [encMat,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

/-- Project a packed LWE challenge to a prefix of its sample columns. -/
def trimLWEWire (p : ℕ × Str × Str × ℕ × Str) : Str :=
  let fields := BeyondDS.untup p.2.2.2.2
  BeyondDS.tup [
    trimEncodedMatrix ((p.1,p.2.1,p.2.2.1,fields.getD 0 []),p.2.2.2.1),
    trimEncodedMatrix ((p.1,[false],p.2.2.1,fields.getD 1 []),p.2.2.2.1)]

theorem trimLWEWire_poly : Poly trimLWEWire := by
  let fields : ℕ × Str × Str × ℕ × Str → List Str := fun p => BeyondDS.untup p.2.2.2.2
  have hf : Poly fields := Poly.comp untupleBits_poly (by fun_prop)
  have h0 := Poly.list_getD_comp [] hf (Automatic.Poly.const 0)
  have h1 := Poly.list_getD_comp [] hf (Automatic.Poly.const 1)
  have hM : Poly (fun p : ℕ × Str × Str × ℕ × Str =>
      trimEncodedMatrix ((p.1,p.2.1,p.2.2.1,(fields p).getD 0 []),p.2.2.2.1)) :=
    Poly.comp (f := trimEncodedMatrix) trimEncodedMatrix_poly
      (Poly.pair (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) h0))) (by fun_prop))
  have hV : Poly (fun p : ℕ × Str × Str × ℕ × Str =>
      trimEncodedMatrix ((p.1,[false],p.2.2.1,(fields p).getD 1 []),p.2.2.2.1)) :=
    Poly.comp (f := trimEncodedMatrix) trimEncodedMatrix_poly
      (Poly.pair (Poly.pair (by fun_prop) (Poly.pair (Automatic.Poly.const ([false] : Str))
        (Poly.pair (by fun_prop) h1))) (by fun_prop))
  exact Poly.comp (f := BeyondDS.tup) tupleBits_poly
    (Poly.comp (f := fun x : Str × Str => [x.1,x.2]) (by fun_prop) (Poly.pair hM hV))

theorem trimLWEWire_exact {q n m M : ℕ} [NeZero q] (h : m ≤ M)
    (A : Matrix (Fin n) (Fin M) (ZMod q)) (b : Fin M → ZMod q)
    (rs cs : Str) (hr : rs.length = n) (hc : cs.length = M) :
    trimLWEWire (q,rs,cs,m,lweWire q (A,b)) = lweWire q (lweColPrefix h (A,b)) := by
  have hParse := BeyondDS.tuple_leftInverse
  unfold trimLWEWire lweWire lweColPrefix
  dsimp only
  rw [hParse]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [trimEncodedMatrix_exact A h _ _ hr hc,
    ← encMat_oneRow b, trimEncodedMatrix_exact (Matrix.of (fun _ : Fin 1 => b)) h _ _ rfl hc]
  exact congrArg (fun s => BeyondDS.tup [encMat q (matColPrefix h A),s])
    (encMat_oneRow (vecPrefix h b))

end PPSLattice
end LWEWirePrefix

section LWEHardForReplay
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

private theorem poly_clog2 : Poly (Nat.clog 2) := by
  have h := Poly.comp (f := Nat.size) nat_size_poly
    (show Poly (fun k : ℕ => k-1) by fun_prop)
  exact ⟨h.program.congr _ (fun n => by simp [clog_two_eq_size_pred])⟩

private theorem poly_decBin : Poly decBin := by
  exact ⟨poly_wordValue.program.congr _ (fun w => (decBin_eq_wordValue w).symm)⟩

private abbrev ReplayInput := Str × Str × Str

/-- Run the chosen-size distinguisher on an ordinary LWE challenge. The
dimension determines both the original security parameter and width bin. -/
def lweForReplay (qCode mCode : Str → Str) (D : RestrictedDec.Adversary) (a : ℕ)
    (samples : ℕ[X]) (p : ReplayInput) : Bool :=
  let ij := pairedDimensionDecode a p.1.length
  let clock := p.1.take ij.1
  let lam := clock.length
  let r0 := reactiveStep D lam [] (BeyondDS.tup []) p.2.2
  let N := decBin ((BeyondDS.untup r0.2).getD 0 [])
  if 1 ≤ N then
    if Nat.clog 2 N = ij.2 then
      let m := (mCode (BeyondDS.tup [encNat lam,encBin N])).length-1
      let q := decBin (qCode (encNat p.1.length))
      let y := trimLWEWire (q,p.1,List.replicate (samples.eval p.1.length) false,m,p.2.1)
      (reactiveStep D lam r0.1 y (p.2.2.drop (D.p.eval lam))).2.headD false
    else false
  else false

theorem lweForReplay_poly (qCode mCode : Str → Str) (hQ : Poly qCode) (hM : Poly mCode)
    (D : RestrictedDec.Adversary) (hD : Poly D.f) (a : ℕ) (samples : ℕ[X]) :
    Poly (lweForReplay qCode mCode D a samples) := by
  let ij (p : ReplayInput) := pairedDimensionDecode a p.1.length
  let clock (p : ReplayInput) := p.1.take (ij p).1
  have hTin : Poly (fun p : ReplayInput => p.2.2) := by fun_prop
  have hIj : Poly ij := Poly.comp (f := pairedDimensionDecode a) (pairedDimensionDecode_poly a) (by fun_prop)
  have hClock : Poly clock := takeBits_poly (by fun_prop) (Poly.comp Poly.fst hIj)
  let first (p : ReplayInput) := reactiveStep D (clock p).length [] (BeyondDS.tup []) p.2.2
  have hFirst : Poly first := Poly.comp (reactiveStep_poly D hD)
    (Poly.pair hClock (Poly.pair (Automatic.Poly.const ([] : Str))
      (Poly.pair (Automatic.Poly.const (BeyondDS.tup ([] : List Str))) hTin)))
  let N (p : ReplayInput) := decBin ((BeyondDS.untup (first p).2).getD 0 [])
  have hN : Poly N := Poly.comp (f := decBin) poly_decBin
    (Poly.list_getD_comp [] (Poly.comp (f := BeyondDS.untup) untupleBits_poly
      (Poly.comp Poly.snd hFirst)) (Automatic.Poly.const 0))
  have hNBin : Poly (fun p : ReplayInput => encBin (N p)) :=
    Poly.comp (f := encBin) poly_binaryDigits hN
  have hLam : Poly (fun p : ReplayInput => encNat (clock p).length) :=
    Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly hClock
  have hArgs := Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f := fun x : Str × Str => [x.1,x.2]) (by fun_prop) (Poly.pair hLam hNBin))
  have hM' := Poly.comp (f := fun w : Str => w.length-1) (by fun_prop)
    (Poly.comp (f := mCode) hM hArgs)
  have hQ' := Poly.comp (f := decBin) poly_decBin
    (Poly.comp (f := qCode) hQ
      (Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly (Poly.fst (α:=Str) (β:=Str×Str))))
  have hSM := Poly.comp (f := fun w : Str => List.replicate (samples.eval w.length) false)
    (poly_falseClock_eval samples) (Poly.fst (α:=Str) (β:=Str×Str))
  have hY := Poly.comp (f := trimLWEWire) trimLWEWire_poly
    (Poly.pair hQ' (Poly.pair (show Poly (fun p : ReplayInput => p.1) by fun_prop)
      (Poly.pair hSM (Poly.pair hM' (show Poly (fun p : ReplayInput => p.2.1) by fun_prop)))))
  have hCap := Poly.comp (f := D.p.eval) (poly_eval_polynomial D.p)
    (Poly.comp (f := List.length) Poly.list_length hClock)
  have hSuffix := dropBits_poly hTin hCap
  have hRun := Poly.comp (reactiveStep_poly D hD)
    (Poly.pair hClock (Poly.pair (Poly.comp Poly.fst hFirst) (Poly.pair hY hSuffix)))
  have hTest := Poly.list_head_comp false (Poly.comp Poly.snd hRun)
  have hGuard := Poly.nat_eq_comp (Poly.comp (f := Nat.clog 2) poly_clog2 hN) (Poly.comp Poly.snd hIj)
  have hFull := Poly.ite_prop (Poly.nat_le_comp (Automatic.Poly.const 1) hN)
    (Poly.ite_prop hGuard hTest (Automatic.Poly.const false)) (Automatic.Poly.const false)
  exact ⟨hFull.program.congr _ (fun p => by simp [lweForReplay,N,first,clock,ij])⟩

noncomputable def lweForTransportDistinguisher (qCode mCode : Str → Str) (D : RestrictedDec.Adversary)
    (a : ℕ) (samples : ℕ[X]) : RestrictedDec.Adversary :=
  ⟨fun input =>
    let fields := BeyondDS.untup input
    let clock := (fields.getD 0 []).drop 1
    BeyondDS.tup [[],[lweForReplay qCode mCode D a samples (clock,fields.getD 2 [],fields.getD 3 [])]],
  D.p+D.p+1⟩

theorem lweForTransportDistinguisher_valid (qCode mCode : Str → Str) (hQ : Poly qCode) (hM : Poly mCode)
    (D : RestrictedDec.Adversary) (hD : Poly D.f) (a : ℕ) (samples : ℕ[X]) :
    (lweForTransportDistinguisher qCode mCode D a samples).Valid := by
  let args := BeyondDS.untup
  have hg (i : ℕ) : Poly (fun w : Str => (args w).getD i []) :=
    Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)
  have hc := dropBits_poly (hg 0) (Automatic.Poly.const 1)
  have hBit := Poly.comp (f := lweForReplay qCode mCode D a samples) (lweForReplay_poly qCode mCode hQ hM D hD a samples)
    (Poly.pair hc (Poly.pair (hg 2) (hg 3)))
  have hOut : Poly (fun b : Bool => BeyondDS.tup [[],[b]]) :=
    Poly.comp (f := BeyondDS.tup) tupleBits_poly (by fun_prop)
  exact ⟨((BooleanLists.packProgram.comp (Poly.comp hOut hBit).program).comp BooleanLists.unpackProgram).stock⟩

theorem lweForTransportDistinguisher_law (qCode mCode : Str → Str) (D : RestrictedDec.Adversary)
    (a : ℕ) (samples : ℕ[X]) (n : ℕ) (y : Str) :
    ((lweForTransportDistinguisher qCode mCode D a samples).activate n [] y).map (fun p => p.2.headD false) =
      (AvgPHETH.uniformDist ((D.p+D.p+1).eval n)).map
        (fun w => lweForReplay qCode mCode D a samples ((encNat n).drop 1,y,w)) := by
  have hRun (w : Str) :
      let out := BeyondDS.untup ((lweForTransportDistinguisher qCode mCode D a samples).f (BeyondDS.tup [encNat n,[],y,w]))
      ((out.getD 1 []).take ((D.p+D.p+1).eval n)).headD false =
        lweForReplay qCode mCode D a samples ((encNat n).drop 1,y,w) := by
    have hDecode := BeyondDS.tuple_leftInverse
    have hp : 1 ≤ (D.p+D.p+1).eval n := by simp
    dsimp only [lweForTransportDistinguisher]
    rw [hDecode]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hDecode]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [List.take_of_length_le (by simpa using hp)]
    rfl
  unfold RestrictedDec.Adversary.activate AvgPHETH.uniformDist
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext w
  exact hRun (List.ofFn w)

end PPSLattice
end LWEHardForReplay

section LWEBlockKernel
namespace PPSLattice
open scoped ENNReal

theorem lweBlock_bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext a
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hx, zero_mul, zero_mul]

end PPSLattice
end LWEBlockKernel

section LWEHardForReplayLaw
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped Polynomial ENNReal

/-- The exact serialized query passed to the second activation after
selecting the leading requested columns. -/
def replayQuery (qCode mCode : Str → Str) (samples : Polynomial ℕ)
    (clock : Str) (lam N : ℕ) (y : Str) : Str :=
  let q := decBin (qCode (encNat clock.length))
  let m := (mCode (BeyondDS.tup [encNat lam,encBin N])).length-1
  trimLWEWire (q,clock,List.replicate (samples.eval clock.length) false,m,y)

private theorem reactiveStep_append_prefix (D : RestrictedDec.Adversary)
    (lam : ℕ) (s y pref suff : Str) (h : pref.length = D.p.eval lam) :
    reactiveStep D lam s y (pref++suff) = reactiveStep D lam s y pref := by
  have ht : (pref++suff).take (D.p.eval lam) = pref.take (D.p.eval lam) := by
    rw [List.take_left' h, ← h, List.take_length]
  simp only [reactiveStep, ht]

/-- Two independent pieces of the ordinary distinguisher's fair tape exactly
replay the original two activated moves, with deterministic rejection when
the first move chose a different recipient-width bin. -/
theorem lweForReplay_law (qCode mCode : Str → Str) (D : RestrictedDec.Adversary) (a : ℕ)
    (samples : Polynomial ℕ) {lam width : ℕ} (clock y : Str)
    (hn : clock.length = pairedDimension a lam width) :
    (AvgPHETH.uniformDist ((D.p+D.p+1).eval clock.length)).map
        (fun tape => lweForReplay qCode mCode D a samples (clock,y,tape)) =
      (D.activate lam [] (BeyondDS.tup [])).bind fun r0 =>
        let N := decBin ((BeyondDS.untup r0.2).getD 0 [])
        if 1 ≤ N ∧ Nat.clog 2 N = width then
          (D.activate lam r0.1 (replayQuery qCode mCode samples clock lam N y)).map
            (fun r => r.2.headD false)
        else PMF.pure false := by
  let n := pairedDimension a lam width
  let w₀ := D.p.eval lam
  let wT := (D.p+D.p+1).eval clock.length
  let w₁ := wT-w₀
  have hLam : lam ≤ clock.length := by rw [hn]; exact pairedDimension_ge _ _ _
  have hBudget : D.p.eval lam ≤ D.p.eval clock.length :=
    OAI.MetricKMedian.Binary.polynomial_eval_mono _ hLam
  have h₀ : w₀ ≤ wT := by dsimp [w₀,wT]; simp; omega
  have h₁ : D.p.eval lam ≤ w₁ := by dsimp [w₁,w₀,wT]; simp; omega
  have hSum : w₀+w₁ = wT := Nat.add_sub_of_le h₀
  have hClock : (clock.take lam).length = lam := by simp [Nat.min_eq_left hLam]
  change (AvgPHETH.uniformDist wT).map _ = _
  rw [← hSum, ← uniformDist_append, PMF.map_bind,
    ← reactiveStep_uniform D lam w₀ [] (BeyondDS.tup []) le_rfl, PMF.bind_map]
  apply lweBlock_bind_congr_support
  intro pref hp
  have hpref : pref.length = D.p.eval lam := uniformDist_support_length _ hp
  rw [PMF.map_comp]
  let r0 := reactiveStep D lam [] (BeyondDS.tup []) pref
  let N := decBin ((BeyondDS.untup r0.2).getD 0 [])
  let second : Str → Bool := fun suff =>
    (reactiveStep D lam r0.1 (replayQuery qCode mCode samples clock lam N y) suff).2.headD false
  have he : ((fun tape => lweForReplay qCode mCode D a samples (clock,y,tape)) ∘ (pref ++ ·)) =
      fun suff => if 1 ≤ N ∧ Nat.clog 2 N = width then second suff else false := by
    funext suff
    have hDrop := List.drop_left' hpref (l₂:=suff)
    dsimp only [Function.comp_def, lweForReplay]
    rw [show pairedDimensionDecode a clock.length = (lam,width) by rw [hn, pairedDimension_decode]]
    dsimp only [Prod.fst, Prod.snd]
    rw [hClock, reactiveStep_append_prefix D lam [] (BeyondDS.tup []) _ _ hpref, hDrop]
    dsimp only [r0,N,second,replayQuery]
    split <;> split <;> simp_all
  rw [he]
  change (AvgPHETH.uniformDist w₁).map (fun suff => if 1 ≤ N ∧ Nat.clog 2 N = width then second suff else false) =
    (if 1 ≤ N ∧ Nat.clog 2 N = width then
       (D.activate lam r0.1 (replayQuery qCode mCode samples clock lam N y)).map (fun r => r.2.headD false)
     else PMF.pure false)
  by_cases h : 1 ≤ N ∧ Nat.clog 2 N = width
  · have hE : (fun suff : Str => if 1 ≤ N ∧ Nat.clog 2 N = width then second suff else false) = second :=
      funext (fun _ => if_pos h)
    rw [hE]
    rw [if_pos h]
    change (AvgPHETH.uniformDist w₁).map ((fun r : Str × Str => r.2.headD false) ∘
      reactiveStep D lam r0.1 (replayQuery qCode mCode samples clock lam N y)) = _
    rw [← PMF.map_comp, reactiveStep_uniform _ _ _ _ _ h₁]
  · have hE : (fun suff : Str => if 1 ≤ N ∧ Nat.clog 2 N = width then second suff else false) =
        Function.const Str false := funext (fun _ => if_neg h)
    rw [hE]
    rw [if_neg h, PMF.map_const]

end PPSLattice
end LWEHardForReplayLaw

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

/-- A count algorithm's output length on supported first moves is bounded by
one polynomial in the paired LWE dimension. -/
theorem replay_sampleCap (m' : ℕ → ℕ → ℕ) (mCode : Str → Str) (hM : Poly mCode)
    (hm : ∀ a : ℕ × ℕ, mCode (BeyondDS.tup [encNat a.1,encBin a.2]) = encNat (m' a.1 a.2))
    (D : RestrictedDec.Adversary) :
    ∃ p : ℕ[X], ∀ (lam n : ℕ) (r0 : Str × Str),
      lam ≤ n → r0 ∈ (D.activate lam [] (BeyondDS.tup [])).support →
      m' lam (decBin ((BeyondDS.untup r0.2).getD 0 [])) ≤ p.eval n := by
  let P : PolyProgram id id mCode :=
    (BooleanLists.packProgram.comp hM.program).comp BooleanLists.unpackProgram
  refine ⟨P.sizeBound.comp (2*X+2*D.p+C 6),?_⟩
  intro lam n r0 hn hr0
  let field := (BeyondDS.untup r0.2).getD 0 []
  let N := decBin field
  have hmCap : r0.2.length ≤ D.p.eval lam := by
    unfold RestrictedDec.Adversary.activate at hr0
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr0
    exact List.length_take_le _ _
  have hF : field.length ≤ D.p.eval lam := (BeyondDS.firstField_length_le _).trans hmCap
  have hN : (encBin N).length ≤ D.p.eval lam := by
    have h := Word.bits_value_length field
    change (decBin field).bits.length ≤ _
    rw [decBin_eq_wordValue]
    exact h.trans hF
  have hDin : D.p.eval lam ≤ D.p.eval n :=
    OAI.MetricKMedian.Binary.polynomial_eval_mono _ hn
  have hLen : (BeyondDS.tup [encNat lam,encBin N]).length ≤ 2*n+2*D.p.eval n+6 := by
    rw [BeyondDS.tup_two_length, encNat_len]
    omega
  have hP := P.length_bound (BeyondDS.tup [encNat lam,encBin N])
  change (mCode (BeyondDS.tup [encNat lam,encBin N])).length ≤
    P.sizeBound.eval (BeyondDS.tup [encNat lam,encBin N]).length at hP
  rw [hm (lam,N), encNat_len] at hP
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_C]
  exact (Nat.le_succ _).trans (hP.trans (OAI.MetricKMedian.Binary.polynomial_eval_mono _ hLen))

end PPSLattice
end LWEHardForSampleCap

section LWEHardForScaling
set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

/-- A polynomial number of terms of one negligible family remain negligible
when every queried index is at least the original security parameter. -/
theorem negligible_sum_paired_bins (p : Polynomial ℕ) (f : ℕ → ℝ)
    (hf : NoisyOWMPC.Negligible f) (a : ℕ) :
    NoisyOWMPC.Negligible (fun lam =>
      ∑ j ∈ Finset.range (p.eval lam+1), f (pairedDimension a lam j)) := by
  refine ⟨fun lam => Finset.sum_nonneg (fun i _ => hf.1 _), ?_⟩
  obtain ⟨d,hd⟩ := polynomial_coarseBound (p+1)
  intro c hc
  obtain ⟨K,hK⟩ := hf.2 (c+(2*d : ℕ)) (by positivity)
  refine ⟨max K 2,fun lam hlam => ?_⟩
  have hlamK : K ≤ lam := (le_max_left _ _).trans hlam
  have hlam2 : 2 ≤ lam := (le_max_right _ _).trans hlam
  have hpos : (0 : ℝ) < lam := by exact_mod_cast (show 0 < lam by omega)
  have hN : p.eval lam+1 ≤ lam^(2*d) := by
    calc
      _ ≤ (lam+2)^d := by simpa using hd lam
      _ ≤ (lam^2)^d := Nat.pow_le_pow_left (by
        rw [pow_two]
        calc
          lam+2 ≤ lam*2 := by omega
          _ ≤ _ := Nat.mul_le_mul_left _ hlam2) _
      _ = _ := (pow_mul ..).symm
  have hNR : ((p.eval lam+1 : ℕ) : ℝ) ≤ (lam : ℝ)^(2*d) := by exact_mod_cast hN
  have hP j : f (pairedDimension a lam j) ≤ (lam : ℝ)^(-(c+(2*d : ℕ))) := by
    have h := pairedDimension_ge a lam j
    exact (hK _ (hlamK.trans h)).trans (Real.rpow_le_rpow_of_nonpos hpos (by exact_mod_cast h)
      (neg_nonpos.mpr (by positivity)))
  calc
    _ ≤ ∑ j ∈ Finset.range (p.eval lam+1), (lam : ℝ)^(-(c+(2*d : ℕ))) :=
      Finset.sum_le_sum (fun i _ => hP i)
    _ = ((p.eval lam+1 : ℕ) : ℝ)*(lam : ℝ)^(-(c+(2*d : ℕ))) := by simp
    _ ≤ (lam : ℝ)^(2*d)*(lam : ℝ)^(-(c+(2*d : ℕ))) :=
      mul_le_mul_of_nonneg_right hNR (by positivity)
    _ = (lam : ℝ)^(-c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
      congr 1
      ring

/-- Exact per-bin simulations suffice for the whole adaptive LWE assumption,
without a sign or cancellation condition on the individual bin advantages. -/
theorem lweHardFor_of_exact_bin_simulation (q χ : ℕ → ℕ) (P : Params)
    (hLWE : LWEHard q χ) (a : ℕ)
    (hSim : ∀ (m' : ℕ → ℕ → ℕ),
      PolyTimeOn (fun x : ℕ × ℕ => BeyondDS.tup [QAlgorithms.Complexity.encNat x.1,encBin x.2])
        (fun x => QAlgorithms.Complexity.encNat (m' x.1 x.2)) →
      ∀ D : RestrictedDec.Adversary, D.Valid →
        ∃ (m : ℕ → ℕ) (B : RestrictedDec.Adversary),
          PolyTimeOn QAlgorithms.Complexity.encNat (fun n => QAlgorithms.Complexity.encNat (m n)) ∧
          B.Valid ∧ ∀ lam width real,
            lweForBinProb P m' D lam width real =
              lweDistProb q χ m B (pairedDimension a lam width) real) :
    LWEHardFor P := by
  intro m' hm' D hD
  obtain ⟨m,B,hm,hB,hEq⟩ := hSim m' hm' D hD
  let g (n : ℕ) := |lweDistProb q χ m B n true-lweDistProb q χ m B n false|
  have hg : NoisyOWMPC.Negligible g := hLWE m hm B hB
  have hnegl := negligible_sum_paired_bins D.p g hg a
  refine ⟨fun _ => abs_nonneg _, ?_⟩
  intro c hc
  obtain ⟨N,hN⟩ := hnegl.2 c hc
  refine ⟨N,fun lam hlam => ?_⟩
  change |lweForProb P m' D lam true-lweForProb P m' D lam false| ≤ _
  calc
    _ = |∑ w ∈ Finset.range (D.p.eval lam+1),
        (lweForBinProb P m' D lam w true-lweForBinProb P m' D lam w false)| := by
      rw [lweForProb_sum_bins, lweForProb_sum_bins, Finset.sum_sub_distrib]
    _ ≤ ∑ w ∈ Finset.range (D.p.eval lam+1),
        |lweForBinProb P m' D lam w true-lweForBinProb P m' D lam w false| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w ∈ Finset.range (D.p.eval lam+1), g (pairedDimension a lam w) := by
      simp [g,hEq]
    _ ≤ _ := hN lam hlam

end PPSLattice
end LWEHardForScaling

section LWEHardForExact
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped Polynomial ENNReal

/-- The compiled dimension-indexed distinguisher has exactly the per-bin
response of the adaptive two-stage distinguisher in either LWE world. -/
theorem lweFor_bin_simulation (q χ : ℕ → ℕ) (P : Params) (a : ℕ)
    (hn : ∀ lam N, 1 ≤ N → P.n lam N = pairedDimension a lam (Nat.clog 2 N))
    (hq : ∀ lam N, 1 ≤ N → P.q lam N = q (P.n lam N))
    (hχ : ∀ lam N, 1 ≤ N → P.chi lam N = χ (P.n lam N))
    (hPrime : ∀ n, (q n).Prime)
    (qCode mCode : Str → Str)
    (hqCode : ∀ n, qCode (encNat n) = encBin (q n))
    (m' : ℕ → ℕ → ℕ) (hmCode : ∀ v : ℕ × ℕ, mCode (BeyondDS.tup [encNat v.1,encBin v.2]) = encNat (m' v.1 v.2))
    (D : RestrictedDec.Adversary) (samples : Polynomial ℕ)
    (hSamples : ∀ (lam n : ℕ) (r0 : Str × Str), lam ≤ n →
      r0 ∈ (D.activate lam [] (BeyondDS.tup [])).support →
      m' lam (decBin ((BeyondDS.untup r0.2).getD 0 [])) ≤ samples.eval n)
    (lam width : ℕ) (real : Bool) :
    lweForBinProb P m' D lam width real =
      lweDistProb q χ samples.eval (lweForTransportDistinguisher qCode mCode D a samples)
        (pairedDimension a lam width) real := by
  let n := pairedDimension a lam width
  let clock := (encNat n).drop 1
  let p₀ := D.activate lam [] (BeyondDS.tup [])
  let X := lweSample (q n) n (samples.eval n) (χ n) real
  letI : NeZero (q n) := ⟨(hPrime n).ne_zero⟩
  have hclk : clock.length = n := by simp [clock,encNat_len]
  have hAdv (y : Str) :
      ((lweForTransportDistinguisher qCode mCode D a samples).activate n [] y).map
          (fun p => p.2.headD false) =
        p₀.bind (fun r0 =>
          let N := decBin ((BeyondDS.untup r0.2).getD 0 [])
          if 1 ≤ N ∧ Nat.clog 2 N = width then
            (D.activate lam r0.1 (replayQuery qCode mCode samples clock lam N y)).map
              (fun r => r.2.headD false)
          else PMF.pure false) := by
    rw [lweForTransportDistinguisher_law]
    have hl := lweForReplay_law qCode mCode D a samples (lam:=lam) (width:=width) clock y hclk
    rw [hclk] at hl
    exact hl
  unfold lweForBinProb lweForBinPMF lweDistProb
  apply congrArg ENNReal.toReal
  apply congrArg (fun P : PMF Bool => P true)
  let test (y : Str) := p₀.bind fun r0 =>
    let N := decBin ((BeyondDS.untup r0.2).getD 0 [])
    if 1 ≤ N ∧ Nat.clog 2 N = width then
      (D.activate lam r0.1 (replayQuery qCode mCode samples clock lam N y)).map
        (fun r => r.2.headD false)
    else PMF.pure false
  let B := lweForTransportDistinguisher qCode mCode D a samples
  have hAdv' : X.bind (fun ab => (B.activate n [] (lweWire (q n) ab)).map
        (fun p => p.2.headD false)) = X.bind (fun ab => test (lweWire (q n) ab)) :=
    congrArg (PMF.bind X) (funext (fun ab => hAdv (lweWire (q n) ab)))
  change _ = X.bind (fun ab => (B.activate n [] (lweWire (q n) ab)).map
    (fun p => p.2.headD false))
  rw [hAdv']
  dsimp only [test]
  rw [PMF.bind_comm X p₀]
  apply lweBlock_bind_congr_support
  intro r0 hr0
  let N := decBin ((BeyondDS.untup r0.2).getD 0 [])
  by_cases h : 1 ≤ N ∧ Nat.clog 2 N = width
  · have hDim : P.n lam N = n := by rw [hn lam N h.1,h.2]
    have hQ : P.q lam N = q n := by rw [hq lam N h.1,hDim]
    have hChi : P.chi lam N = χ n := by rw [hχ lam N h.1,hDim]
    have hm : m' lam N ≤ samples.eval n :=
      hSamples lam n r0 (pairedDimension_ge _ _ _) hr0
    have hProjection (ab : Matrix (Fin n) (Fin (samples.eval n)) (ZMod (q n)) ×
        (Fin (samples.eval n) → ZMod (q n))) :
        replayQuery qCode mCode samples clock lam N (lweWire (q n) ab) =
          lweWire (q n) (lweColPrefix hm ab) := by
      rcases ab with ⟨A,b⟩
      unfold replayQuery
      rw [hmCode (lam,N)]
      simp only [hclk,hqCode,decBin_eq_wordValue,encBin,Word.value_bits,
        encNat_len,Nat.add_sub_cancel]
      exact trimLWEWire_exact hm A b clock _ hclk List.length_replicate
    change (if 1 ≤ N ∧ Nat.clog 2 N = width then _ else _) =
      (X.bind fun ab => if 1 ≤ N ∧ Nat.clog 2 N = width then _ else _)
    simp only [if_pos h]
    rw [hQ,hDim,hChi]
    have hlwe := lweSample_colPrefix (q n) n (m' lam N) (samples.eval n) (χ n) real hm
    rw [← hlwe, PMF.bind_map]
    change X.bind (fun ab => (D.activate lam r0.1 (lweWire (q n) (lweColPrefix hm ab))).map
          (fun r => r.2.headD false)) =
      X.bind (fun ab => (D.activate lam r0.1
          (replayQuery qCode mCode samples clock lam N (lweWire (q n) ab))).map
          (fun r => r.2.headD false))
    apply congrArg (PMF.bind X)
    funext ab
    rw [hProjection]
  · change (if 1 ≤ N ∧ Nat.clog 2 N = width then _ else _) =
      (X.bind fun ab => if 1 ≤ N ∧ Nat.clog 2 N = width then _ else _)
    simp [h]

/-- Ordinary LWE hardness transports to the adaptive chosen-size version
when each family dimension injectively encodes the security parameter and
the recipient-count width. The original encoding and activation conventions
are preserved exactly. -/
theorem lweHardFor_pairedDimension_of_machine_conversion
    (hConvert : ∀ {f : Str → Str}, PolyTimeComputable f → Poly f)
    (q χ : ℕ → ℕ) (P : Params) (a : ℕ)
    (hn : ∀ lam N, 1 ≤ N → P.n lam N = pairedDimension a lam (Nat.clog 2 N))
    (hq : ∀ lam N, 1 ≤ N → P.q lam N = q (P.n lam N))
    (hχ : ∀ lam N, 1 ≤ N → P.chi lam N = χ (P.n lam N))
    (hPrime : ∀ n, (q n).Prime)
    (hqCode : PolyTimeOn encNat (fun n => encBin (q n)))
    (hLWE : LWEHard q χ) : LWEHardFor P := by
  obtain ⟨qCode,hQ,hQeq⟩ := hqCode
  apply lweHardFor_of_exact_bin_simulation q χ P hLWE a
  intro m' hm D hD
  obtain ⟨mCode,hM,hMeq⟩ := hm
  obtain ⟨samples,hSamples⟩ := replay_sampleCap m' mCode (hConvert hM) hMeq D
  let B := lweForTransportDistinguisher qCode mCode D a samples
  refine ⟨samples.eval,B,evalSamples_polyTime samples,?_,?_⟩
  · exact lweForTransportDistinguisher_valid qCode mCode (hConvert hQ) (hConvert hM) D
      (hConvert hD) a samples
  · exact lweFor_bin_simulation q χ P a hn hq hχ hPrime qCode mCode hQeq m' hMeq D samples hSamples

end PPSLattice
end LWEHardForExact

theorem solution (q χ : ℕ → ℕ) (P : PPSLattice.Params) (a : ℕ)
    (hn : ∀ lam N, 1 ≤ N → P.n lam N = (Nat.pair lam (Nat.clog 2 N)+2)^(2^a))
    (hq : ∀ lam N, 1 ≤ N → P.q lam N = q (P.n lam N))
    (hχ : ∀ lam N, 1 ≤ N → P.chi lam N = χ (P.n lam N))
    (hPrime : ∀ n, (q n).Prime)
    (hqCode : PPSLattice.PolyTimeOn QAlgorithms.Complexity.encNat (fun n => PPSLattice.encBin (q n)))
    (hLWE : PPSLattice.LWEHard q χ) : PPSLattice.LWEHardFor P :=
  PPSLattice.lweHardFor_pairedDimension_of_machine_conversion
    (fun h => PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable h) q χ P a hn hq hχ hPrime hqCode hLWE
