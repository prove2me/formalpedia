-- Prove2me | solution 1 for LL_S106SplitDecomp93.bracket_A7_lower
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T21:25:20.647935+00:00
-- url     : https://prove2.me/submissions/267015dc-a38f-409b-a2ad-20803fdb602c

-- OpenAI Codex for Barry Zhou. Riesel and Vaughan, On sums of primes.
-- Reduce the slow prime series to logarithmic moments at integer arguments.
import Mathlib
import Definitions.hex_c5.hex_b6.Def_LL_S106SplitDecomp93_Lsum
import Definitions.hex_74.hex_b9.Def_LL_S106SplitDecomp93_cseq
import Definitions.hex_ef.hex_55.Def_LL_S106SplitDecomp93_gamma1Seq
import Definitions.hex_7a.hex_78.Def_LL_S106SplitDecomp93_stieltjes1
import Definitions.hex_65.hex_0b.Def_LL_S106SplitDecomp93_A0
import Definitions.hex_b3.hex_32.Def_LL_S106SplitDecomp93_A1
import Definitions.hex_27.hex_83.Def_LL_S106SplitDecomp93_A2
import Definitions.hex_d0.hex_27.Def_LL_S106SplitDecomp93_A3
import Definitions.hex_dd.hex_07.Def_LL_S106SplitDecomp93_A4
import Definitions.hex_39.hex_12.Def_LL_S106SplitDecomp93_A7one
import Definitions.hex_24.hex_3f.Def_LL_S106SplitDecomp93_A7

open Real

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

noncomputable section
namespace APrime
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

def Z (k : ℕ) := ∑' n : ℕ, (1:ℝ)/(n:ℝ)^k
def D (k : ℕ) := ∑' n : ℕ, Real.log n/(n:ℝ)^k
def F (k : ℕ) := ∑' p : ℕ, if p.Prime then Real.log p / ((p:ℝ)^k - 1) else 0

-- At positive integer arguments the zero term vanishes on both sides.
private lemma term_real (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℝ) (g : ℕ → ℂ)
    (he : ∀ n, g n = (f n : ℂ)) :
    LSeries.term g (k : ℂ) = fun n => ((f n / (n : ℝ)^k : ℝ) : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  funext n
  rw [LSeries.term_of_ne_zero' hk0, he, Complex.cpow_natCast]
  push_cast
  rfl

private lemma arg_gt (k : ℕ) (hk : 2 ≤ k) : 1 < (k : ℂ).re := by
  rw [Complex.natCast_re]
  exact_mod_cast (show 1 < k by omega)

theorem summable_Z (k : ℕ) (hk : 2 ≤ k) : Summable (fun n : ℕ => (1:ℝ)/(n:ℝ)^k) := by
  have h := LSeriesSummable_one_iff.mpr (arg_gt k hk)
  rw [LSeriesSummable, term_real k hk (fun _ => 1) 1 (by simp)] at h
  exact Complex.summable_ofReal.mp h

private lemma summable_vm (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun n : ℕ => Λ n / (n : ℝ)^k) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (arg_gt k hk)
  rw [LSeriesSummable, term_real k hk (fun n => Λ n) ↗Λ (fun _ => rfl)] at h
  exact Complex.summable_ofReal.mp h

-- All positive powers of a fixed prime contribute one geometric series.
private lemma prime_tail (k : ℕ) (hk : 2 ≤ k) (p : Nat.Primes) :
    (∑' j : ℕ, Λ ((p : ℕ)^(j+1)) / (((p : ℕ)^(j+1) : ℕ) : ℝ)^k) =
    Real.log (p : ℕ) / (((p : ℕ) : ℝ)^k - 1) := by
  let b := ((p : ℕ) : ℝ)^k
  have hb : 1 < b := one_lt_pow₀ (by exact_mod_cast p.prop.one_lt) (by omega)
  have hb0 : 0 < b := by linarith
  have hbinv : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  calc
    _ = ∑' j : ℕ, (Real.log (p : ℕ) / b) * (b⁻¹)^j := by
      refine tsum_congr fun j => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime p.prop, Nat.cast_pow, ← pow_mul,
        Nat.mul_comm (j+1) k, pow_mul, pow_succ]
      change Real.log (p : ℕ) / (b^j * b) = _
      rw [inv_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    _ = Real.log (p : ℕ) / (b - 1) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hbinv]
      have h1 : 0 < b - 1 := sub_pos.mpr hb
      have h2 : 0 < 1 - b⁻¹ := sub_pos.mpr hbinv
      field_simp

private lemma has_F (k : ℕ) (hk : 2 ≤ k) :
    HasSum (fun p : ℕ => if p.Prime then Real.log p / ((p:ℝ)^k - 1) else 0)
      (∑' n : ℕ, Λ n / (n : ℝ)^k) := by
  let g (n : ℕ) := Λ n / (n : ℝ)^k
  let f (p : ℕ) := Real.log p / ((p:ℝ)^k - 1)
  have hg : Summable g := summable_vm k hk
  have hs : Function.support g ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra h
    exact hn (by simp [g, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h])
  have hprod : Summable (fun z : Nat.Primes × ℕ => g ((z.1 : ℕ)^(z.2+1))) :=
    hg.comp_injective (Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective)
  have hp : HasSum (fun p : Nat.Primes => f p) (∑' n : ℕ, g n) := by
    rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hg hs]
    exact hprod.prod.hasSum.congr_fun (fun p => (prime_tail k hk p).symm)
  have hi := (hasSum_subtype_iff_indicator (s := {n : ℕ | n.Prime}) (f := f)).mp hp
  refine hi.congr_fun fun p => ?_
  by_cases h : p.Prime <;> simp [Set.indicator, f, h]

theorem summable_F (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun p : ℕ => if p.Prime then Real.log p / ((p:ℝ)^k - 1) else 0) :=
  (has_F k hk).summable

-- Apply the Dirichlet convolution Λ * 1 = log to the two convergent sums.
private lemma has_D (k : ℕ) (hk : 2 ≤ k) :
    HasSum (fun n : ℕ => Real.log n/(n:ℝ)^k) (Z k * F k) := by
  have hz : LSeriesHasSum 1 k (Z k : ℂ) := by
    rw [LSeriesHasSum, term_real k hk (fun _ => 1) 1 (by simp), Complex.hasSum_ofReal]
    exact (summable_Z k hk).hasSum
  have hf : LSeriesHasSum ↗Λ k (F k : ℂ) := by
    rw [LSeriesHasSum, term_real k hk (fun n => Λ n) ↗Λ (fun _ => rfl), Complex.hasSum_ofReal]
    unfold F
    rw [(has_F k hk).tsum_eq]
    exact (summable_vm k hk).hasSum
  have h := hf.convolution hz
  rw [ArithmeticFunction.convolution_vonMangoldt_const_one, LSeriesHasSum,
    term_real k hk (fun n => Real.log n) ↗Complex.log (fun n => Complex.natCast_log.symm),
    mul_comm, ← Complex.ofReal_mul, Complex.hasSum_ofReal] at h
  exact h

theorem summable_D (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun n : ℕ => Real.log n/(n:ℝ)^k) :=
  (has_D k hk).summable

theorem identity (k : ℕ) (hk : 2 ≤ k) : D k = Z k * F k :=
  (has_D k hk).tsum_eq

end APrime
end

noncomputable section
namespace APrime
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

def E (k : ℕ) := ∑' n : ℕ, (Real.log n)^2 / (n:ℝ)^k
def G (k : ℕ) :=
  ∑' p : ℕ, if p.Prime then (Real.log p)^2 * (p:ℝ)^k / ((p:ℝ)^k-1)^2 else 0

-- On the divisor antidiagonal, log n splits as log d + log (n/d).
private lemma log_convolution (f g : ℕ → ℂ) :
    LSeries.logMul (f ⍟ g) = LSeries.logMul f ⍟ g + f ⍟ LSeries.logMul g := by
  funext n
  simp only [LSeries.logMul, LSeries.convolution_def, Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ⟨ha, hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal ht
  have hlog : Complex.log n = Complex.log t.1 + Complex.log t.2 := by
    rw [← Complex.natCast_log, ← Complex.natCast_log, ← Complex.natCast_log,
      ← Complex.ofReal_add, ← Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb),
      ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp ht).1]
  rw [hlog]
  ring

private lemma vm_log_term (k : ℕ) (hk : 2 ≤ k) :
    LSeries.term (LSeries.logMul ↗Λ) k =
      fun n : ℕ => ((Real.log n * Λ n / (n:ℝ)^k : ℝ) : ℂ) := by
  apply term_real k hk
  intro n
  rw [Complex.ofReal_mul, Complex.natCast_log]

private lemma summable_vm_log (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun n : ℕ => Real.log n * Λ n / (n : ℝ)^k) := by
  have ha : LSeries.abscissaOfAbsConv ↗Λ ≤ ((1:ℝ) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)
  have h : LSeriesSummable (LSeries.logMul ↗Λ) k :=
    LSeriesSummable_logMul_of_lt_re (ha.trans_lt (EReal.coe_lt_coe_iff.mpr (arg_gt k hk)))
  rw [LSeriesSummable, vm_log_term k hk] at h
  exact Complex.summable_ofReal.mp h

-- The exponent j+1 contributes its multiplicity in log(p^(j+1)).
private lemma second_prime_tail (k : ℕ) (hk : 2 ≤ k) (p : Nat.Primes) :
    (∑' j : ℕ, Real.log (((p : ℕ)^(j+1) : ℕ) : ℝ) * Λ ((p : ℕ)^(j+1)) /
      (((p : ℕ)^(j+1) : ℕ) : ℝ)^k) =
    (Real.log (p : ℕ))^2 * ((p : ℕ) : ℝ)^k / (((p : ℕ) : ℝ)^k - 1)^2 := by
  let b := ((p : ℕ) : ℝ)^k
  have hb : 1 < b := one_lt_pow₀ (by exact_mod_cast p.prop.one_lt) (by omega)
  have hb0 : 0 < b := by linarith
  have hbinv : ‖b⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < b⁻¹)]
    exact inv_lt_one_of_one_lt₀ hb
  calc
    _ = ∑' j : ℕ, (Real.log (p : ℕ)^2 / b) * (((j+1).choose 1 : ℝ) * (b⁻¹)^j) := by
      refine tsum_congr fun j => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime p.prop, Nat.cast_pow, Real.log_pow,
        ← pow_mul, Nat.mul_comm (j+1) k, pow_mul, pow_succ, Nat.choose_one_right]
      change ((j+1 : ℕ) : ℝ) * Real.log (p : ℕ) * Real.log (p : ℕ) / (b^j * b) = _
      rw [inv_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    _ = Real.log (p : ℕ)^2 * b / (b - 1)^2 := by
      rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one 1 hbinv,
        show 1 + 1 = 2 by rfl, show 1 - b⁻¹ = (b - 1) / b by field_simp, div_pow]
      have h1 : 0 < b - 1 := sub_pos.mpr hb
      field_simp

private lemma has_G (k : ℕ) (hk : 2 ≤ k) :
    HasSum (fun p : ℕ => if p.Prime then (Real.log p)^2 * (p:ℝ)^k / ((p:ℝ)^k-1)^2 else 0)
      (∑' n : ℕ, Real.log n * Λ n / (n : ℝ)^k) := by
  let g (n : ℕ) := Real.log n * Λ n / (n : ℝ)^k
  let f (p : ℕ) := (Real.log p)^2 * (p:ℝ)^k / ((p:ℝ)^k-1)^2
  have hg : Summable g := summable_vm_log k hk
  have hs : Function.support g ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra h
    exact hn (by simp [g, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h])
  have hprod : Summable (fun z : Nat.Primes × ℕ => g ((z.1 : ℕ)^(z.2+1))) :=
    hg.comp_injective (Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective)
  have hp : HasSum (fun p : Nat.Primes => f p) (∑' n : ℕ, g n) := by
    rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hg hs]
    exact hprod.prod.hasSum.congr_fun (fun p => (second_prime_tail k hk p).symm)
  have hi := (hasSum_subtype_iff_indicator (s := {n : ℕ | n.Prime}) (f := f)).mp hp
  refine hi.congr_fun fun p => ?_
  by_cases h : p.Prime <;> simp [Set.indicator, f, h]

theorem summable_G (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun p : ℕ => if p.Prime then (Real.log p)^2 * (p:ℝ)^k / ((p:ℝ)^k-1)^2 else 0) :=
  (has_G k hk).summable

private lemma has_E (k : ℕ) (hk : 2 ≤ k) :
    HasSum (fun n : ℕ => (Real.log n)^2/(n:ℝ)^k) (Z k * G k + D k * F k) := by
  have hz : LSeriesHasSum 1 k (Z k : ℂ) := by
    rw [LSeriesHasSum, term_real k hk (fun _ => 1) 1 (by simp), Complex.hasSum_ofReal]
    exact (summable_Z k hk).hasSum
  have hd : LSeriesHasSum ↗Complex.log k (D k : ℂ) := by
    rw [LSeriesHasSum, term_real k hk (fun n => Real.log n) ↗Complex.log
      (fun n => Complex.natCast_log.symm), Complex.hasSum_ofReal]
    exact (summable_D k hk).hasSum
  have hf : LSeriesHasSum ↗Λ k (F k : ℂ) := by
    rw [LSeriesHasSum, term_real k hk (fun n => Λ n) ↗Λ (fun _ => rfl), Complex.hasSum_ofReal]
    unfold F
    rw [(has_F k hk).tsum_eq]
    exact (summable_vm k hk).hasSum
  have hg : LSeriesHasSum (LSeries.logMul ↗Λ) k (G k : ℂ) := by
    rw [LSeriesHasSum, vm_log_term k hk, Complex.hasSum_ofReal]
    unfold G
    rw [(has_G k hk).tsum_eq]
    exact (summable_vm_log k hk).hasSum
  have h := (hg.convolution hz).add (hf.convolution hd)
  have hconv := log_convolution ↗Λ 1
  have hlog : LSeries.logMul 1 = ↗Complex.log := by
    funext n
    simp [LSeries.logMul]
  rw [ArithmeticFunction.convolution_vonMangoldt_const_one, hlog] at hconv
  have he (n : ℕ) : LSeries.logMul ↗Complex.log n = ((Real.log n ^ 2 : ℝ) : ℂ) := by
    rw [LSeries.logMul, Complex.ofReal_pow, Complex.natCast_log, sq]
  rw [← hconv, LSeriesHasSum, term_real k hk (fun n => (Real.log n)^2) _ he,
    mul_comm (G k : ℂ), mul_comm (F k : ℂ), ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.hasSum_ofReal] at h
  exact h

theorem summable_E (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun n : ℕ => (Real.log n)^2 / (n:ℝ)^k) :=
  (has_E k hk).summable

theorem second_identity (k : ℕ) (hk : 2 ≤ k) : E k = Z k * G k + D k * F k :=
  (has_E k hk).tsum_eq

end APrime
end

open Finset

namespace AFinite
def sumQ (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => sumQ f n + f n

def tQ (n : ℕ) : ℚ := ((n:ℚ) - 2^n.log2) / (n + 2^n.log2 : ℚ)
def poly (t : ℚ) := sumQ (fun i => t^(2*i+1) / (2*i+1 : ℚ)) 15
def lo (n : ℕ) : ℚ :=
  if n = 0 then 0 else n.log2 * (69314718055994 / 100000000000000 : ℚ) + 2*poly (tQ n)
def hi (n : ℕ) : ℚ :=
  if n = 0 then 0 else n.log2 * (69314718055996 / 100000000000000 : ℚ) +
    2*(poly (tQ n) + tQ n ^ 31 / (1-tQ n^2))

def logSum (f : ℕ → ℚ) (k : ℕ) := sumQ (fun n => f n / (n:ℚ)^k) 128
def invSum (k : ℕ) := sumQ (fun n => 1/(n:ℚ)^k) 128
def primeSum (f : ℕ → ℚ) := sumQ (fun n => if n.Prime then
    f n / ((n:ℚ)*(n+1)*(n^3-1)) else 0) 128

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

theorem ztwo :
    1637090969 / 10^9 ≤ invSum 2 ∧ invSum 2 ≤ 1637090970 / 10^9 := by decide +kernel

theorem zthree :
    1202026146 / 10^9 ≤ invSum 3 ∧ invSum 3 ≤ 1202026147 / 10^9 := by decide +kernel

theorem dtwo :
    891680849 / 10^9 ≤ logSum lo 2 ∧ logSum hi 2 ≤ 891680851 / 10^9 := by decide +kernel

theorem dthree :
    197961750 / 10^9 ≤ logSum lo 3 ∧ logSum hi 3 ≤ 197961751 / 10^9 := by decide +kernel

theorem primes :
    20582934 / 10^9 ≤ primeSum lo ∧ primeSum hi ≤ 20582935 / 10^9 := by decide +kernel

end AFinite

open Finset
namespace AFinite

lemma sum_cast (f : ℕ → ℚ) (m : ℕ) :
    (sumQ f m : ℝ) = ∑ n ∈ range m, (f n : ℝ) := by
  induction m with
  | zero => simp [sumQ]
  | succ m ih => rw [sumQ,Rat.cast_add,ih,sum_range_succ]

lemma betterTwo : 0.69314718055994 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.69314718055996 := by
  have ha := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 15
  have hb := Real.log_div_le_sum_range_add (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 15
  norm_num [sum_range_succ] at ha hb
  constructor <;> linarith only [ha,hb]

lemma log_bounds (n : ℕ) : (lo n : ℝ) ≤ Real.log n ∧ Real.log n ≤ (hi n : ℝ) := by
  by_cases hn : n = 0
  · simp [lo,hi,hn]
  have hn' : 0 < (n : ℝ) := by positivity
  let b : ℝ := 2^n.log2
  have hb : 0 < b := by unfold b; positivity
  have hbn : b ≤ n := by unfold b; exact_mod_cast Nat.log2_self_le hn
  let t := (tQ n : ℝ)
  have ht : t = ((n:ℝ)-b)/(n+b) := by
    unfold t tQ b
    push_cast
    rfl
  have h0 : 0 ≤ t := ht.symm ▸ div_nonneg (sub_nonneg.mpr hbn) (by positivity)
  have h1 : t < 1 := by rw [ht]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have he : (1+t)/(1-t) = (n:ℝ)/b := by
    rw [div_eq_div_iff (by linarith) hb.ne',ht]
    field_simp
    ring
  have hpoly : (poly (tQ n) : ℝ) =
      ∑ i ∈ range 15, t^(2*i+1)/(2*i+1:ℝ) := by
    rw [poly, sum_cast]
    unfold t
    push_cast
    rfl
  have hl := Real.sum_range_le_log_div h0 h1 15
  have hu := Real.log_div_le_sum_range_add h0 h1 15
  rw [he,Real.log_div hn'.ne' hb.ne',← hpoly] at hl hu
  have hlog : Real.log b = n.log2 * Real.log 2 := Real.log_pow _ _
  have ha := mul_le_mul_of_nonneg_left betterTwo.1 (Nat.cast_nonneg (α:=ℝ) n.log2)
  have hz := mul_le_mul_of_nonneg_left betterTwo.2 (Nat.cast_nonneg (α:=ℝ) n.log2)
  rw [lo,hi,if_neg hn,if_neg hn]
  push_cast
  constructor
  · linarith only [hl,hlog,ha]
  · change _ ≤ _ + 2 * ((poly (tQ n) : ℝ) + t^31/(1-t^2))
    linarith only [hu,hlog,hz]

lemma inv_cast (k : ℕ) :
    (invSum k : ℝ) = ∑ n ∈ range 128, 1 / (n:ℝ)^k := by
  rw [invSum,sum_cast]
  push_cast
  rfl

lemma log_compare (k : ℕ) :
    (logSum lo k : ℝ) ≤ ∑ n ∈ range 128, Real.log n / (n:ℝ)^k ∧
    ∑ n ∈ range 128, Real.log n / (n:ℝ)^k ≤ (logSum hi k : ℝ) := by
  unfold logSum
  rw [sum_cast,sum_cast]
  push_cast
  exact ⟨sum_le_sum fun i _ => div_le_div_of_nonneg_right (log_bounds i).1 (by positivity),
    sum_le_sum fun i _ => div_le_div_of_nonneg_right (log_bounds i).2 (by positivity)⟩

noncomputable def rem (n : ℕ) : ℝ := if n.Prime then
    Real.log n / ((n:ℝ)*(n+1)*(n^3-1)) else 0

lemma prime_cast (f : ℕ → ℚ) :
    (primeSum f : ℝ) = ∑ n ∈ range 128, if n.Prime then
    (f n:ℝ) / ((n:ℝ)*(n+1)*(n^3-1)) else 0 := by
  rw [primeSum,sum_cast]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> push_cast <;> rfl

lemma prime_compare :
    0.020582934 ≤ ∑ n ∈ range 128, rem n ∧ ∑ n ∈ range 128, rem n ≤ 0.020582935 := by
  have h : (0.020582934:ℝ) ≤ primeSum lo ∧ (primeSum hi:ℝ) ≤ 0.020582935 := by
    have h₁ := Rat.cast_le (K:=ℝ) |>.mpr primes.1
    have h₂ := Rat.cast_le (K:=ℝ) |>.mpr primes.2
    norm_num at h₁ h₂ ⊢
    exact ⟨h₁,h₂⟩
  rw [prime_cast,prime_cast] at h
  have hpos (n : ℕ) (hn : n.Prime) : 0 ≤ (n:ℝ)*(n+1)*(n^3-1) := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn.one_le
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ this))
  refine ⟨h.1.trans (sum_le_sum ?_), le_trans (sum_le_sum ?_) h.2⟩
  · intro n _
    unfold rem
    split_ifs with hn
    · exact div_le_div_of_nonneg_right (log_bounds n).1 (hpos n hn)
    · exact le_rfl
  · intro n _
    unfold rem
    split_ifs with hn
    · exact div_le_div_of_nonneg_right (log_bounds n).2 (hpos n hn)
    · exact le_rfl

end AFinite

open Finset
namespace AFinite
lemma rem_nonneg (p : ℕ) : 0 ≤ rem p := by
  unfold rem
  split_ifs with hp
  · have h : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    exact div_nonneg (Real.log_nonneg h) (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ h)))
  · exact le_rfl

private lemma rem_step (p : ℕ) (hp : (128:ℝ) ≤ p) :
    rem p ≤ 1/(20*((p:ℝ)-1)^3) - 1/(20*(p:ℝ)^3) := by
  have hx : 0 < (p:ℝ) := by linarith
  have hx' : 0 < (p:ℝ)-1 := by linarith
  have h₂ : (2:ℝ)^2 ≤ (p:ℝ)^2 := by gcongr; linarith
  have h₃ : (2:ℝ)^3 ≤ (p:ℝ)^3 := by gcongr; linarith
  have hlog : Real.log p ≤ p / 20 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (p:ℝ)/2^7 by positivity)
    rw [Real.log_div hx.ne' (by norm_num),Real.log_pow] at h
    norm_num at h
    linarith only [h,hp,Real.log_two_lt_d9]
  calc
    rem p ≤ 1/(20*(p:ℝ)^4) := by
      unfold rem
      split_ifs
      · have ha : 0 < (p:ℝ)^3-1 := by linarith
        have hden : (p:ℝ)^5 ≤ (p:ℝ)*(p+1)*(p^3-1) := by
          have hh : (p:ℝ)^3 ≥ p+1 := by nlinarith only [h₂,hp,mul_le_mul_of_nonneg_right h₂ hx.le]
          nlinarith only [mul_le_mul_of_nonneg_left hh hx.le]
        have hm := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ 20*(p:ℝ)^4)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hm,hden]
      · positivity
    _ ≤ _ := by
      field_simp
      have hh : (p:ℝ)^3 ≥ p^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ p by linarith) (sq_nonneg (p:ℝ))]
      nlinarith only [h₂,hh,hp,mul_le_mul_of_nonneg_left h₂ hx.le]

theorem correction : Summable rem ∧
    0.020582934 ≤ ∑' n, rem n ∧ ∑' n, rem n ≤ 0.020582960 := by
  let f (i : ℕ) := 1/(20*((i:ℝ)+127)^3)
  have h (N : ℕ) : (∑ i ∈ range N, rem (i+128)) ≤ 0.000000025 := by
    calc
      _ ≤ ∑ i ∈ range N, (f i - f (i+1)) := by
        refine sum_le_sum fun i _ => ?_
        have h := rem_step (i+128) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i])
        apply h.trans_eq
        unfold f
        push_cast
        ring
      _ = f 0 - f N := sum_range_sub' f N
      _ ≤ f 0 := sub_le_self _ (by dsimp [f]; positivity)
      _ ≤ _ := by norm_num [f]
  have hs : Summable rem :=
    (summable_nat_add_iff 128).mp (summable_of_sum_range_le (fun i => rem_nonneg (i+128)) h)
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add 128]
  exact ⟨prime_compare.1.trans (le_add_of_nonneg_right (tsum_nonneg fun _ => rem_nonneg _)),
    (add_le_add prime_compare.2 (Real.tsum_le_of_sum_range_le (fun i => rem_nonneg (i+128)) h)).trans
      (by norm_num)⟩

end AFinite

noncomputable section
namespace ATail
open Filter Finset
open scoped Topology

set_option maxHeartbeats 1400000

/-- Squeeze a positive series between two telescoping first differences. -/
private lemma enclose {l h f : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0))
    (hf : ∀ x : ℝ, 128 ≤ x → 0 ≤ f x)
    (lo : ∀ x : ℝ, 128 ≤ x → l x - l (x+1) ≤ f x)
    (hi : ∀ x : ℝ, 128 ≤ x → f x ≤ h x - h (x+1)) :
    l 128 ≤ (∑' n : ℕ, f ((n : ℝ)+128)) ∧ (∑' n : ℕ, f ((n : ℝ)+128)) ≤ h 128 := by
  let F (n : ℕ) := f ((n : ℝ) + 128)
  let Δ (u : ℝ → ℝ) (n : ℕ) := u ((n : ℝ)+128) - u ((n : ℝ)+128+1)
  have telesc (u : ℝ → ℝ) (hu : Tendsto u atTop (𝓝 0)) :
      Tendsto (fun n : ℕ => ∑ i ∈ range n, Δ u i) atTop (𝓝 (u 128)) := by
    have he (n : ℕ) : (∑ i ∈ range n, Δ u i) = u 128 - u ((n:ℝ)+128) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,ih]
        unfold Δ
        rw [Nat.cast_succ,add_right_comm (n:ℝ) 1 128]
        ring
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+128) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 128))
        tendsto_natCast_atTop_atTop
    simp_rw [he]
    simpa [Function.comp_def] using (tendsto_const_nhds (x := u 128)).sub (hu.comp ht)
  have hn (n : ℕ) : (128:ℝ) ≤ n + 128 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hf' : ∀ n, 0 ≤ F n := fun n => hf _ (hn n)
  have hi' : ∀ n, F n ≤ Δ h n := fun n => hi _ (hn n)
  have hs : HasSum (Δ h) (h 128) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => (hf' n).trans (hi' n)) _).mpr (telesc h hh)
  have hF := Summable.of_nonneg_of_le hf' hi' hs.summable
  exact ⟨le_of_tendsto_of_tendsto' (telesc l hl) hF.hasSum.tendsto_sum_nat
    (fun n => sum_le_sum fun i _ => lo _ (hn i)),
    (hF.tsum_le_tsum hi' hs.summable).trans hs.tsum_eq.le⟩

private def L (x : ℝ) := 1/x - 1/(2*x^2) + 1/(3*x^3) - 1/(4*x^4)

private lemma log_step (x : ℝ) (hx : 128 ≤ x) :
    L x - 2/x^5 ≤ Real.log (x+1) - Real.log x ∧
    Real.log (x+1) - Real.log x ≤ L x + 2/x^5 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1/x < 1 := (div_lt_iff₀ hx0).mpr (by linarith)
  have hs : |-(1/x)| < 1 := by rw [abs_neg, abs_of_pos (by positivity : 0 < 1/x)]; exact hx1
  have h := Real.abs_log_sub_add_sum_range_le hs 4
  have hp : (∑ i ∈ range 4, (-(1/x))^(i+1) / ((i:ℝ)+1)) = -L x := by
    norm_num [sum_range_succ,L]
    ring
  have he : Real.log (1 - -(1/x)) = Real.log (x+1) - Real.log x := by
    rw [show 1 - -(1/x) = (x+1)/x by field_simp; ring,
      Real.log_div (by positivity) hx0.ne']
  rw [hp,he,abs_neg (1/x),abs_of_pos (by positivity : 0 < 1/x)] at h
  have hu : (1/x)^5 / (1-1/x) ≤ 2/x^5 := by
    have hh : 0 < 1 - 1/x := by linarith
    rw [div_le_iff₀ hh]
    field_simp
    linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.trans hu)
  constructor <;> linarith only [h₁,h₂]

/-- Approximate antiderivatives in the variable 1/x. -/
private def Z (p : ℝ → ℝ) (x : ℝ) := x⁻¹ * p x⁻¹
private def D (p c : ℝ → ℝ) (x : ℝ) := Real.log x * Z p x + Z c x

private lemma zlim {p : ℝ → ℝ} (hp : Continuous p) : Tendsto (Z p) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  unfold Z
  simpa [Function.comp_def] using ht.mul ((hp.tendsto 0).comp ht)

private lemma dlim {p c : ℝ → ℝ} (hp : Continuous p) (hc : Continuous c) :
    Tendsto (D p c) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  rw [show D p c = (fun x => Real.log x / x * p x⁻¹ + Z c x) by funext x; rw [D,Z]; ring]
  simpa [Function.comp_def] using (hl.mul ((hp.tendsto 0).comp ht)).add (zlim hc)

private lemma lower {k : ℕ} {p c : ℝ → ℝ}
    (hp : ∀ x, 0 < x → 0 ≤ Z p x)
    (hz : ∀ x : ℝ, 128 ≤ x → Z p x - Z p (x+1) ≤ 1/x^k)
    (hc : ∀ x : ℝ, 128 ≤ x → Z c x - Z c (x+1) ≤ (L x - 2/x^5) * Z p (x+1))
    (x : ℝ) (hx : 128 ≤ x) :
    D p c x - D p c (x+1) ≤ Real.log x / x^k := by
  have h₁ := mul_le_mul_of_nonneg_left (hz x hx) (Real.log_nonneg (by linarith : 1 ≤ x))
  have h₂ := mul_le_mul_of_nonneg_right (log_step x hx).1 (hp (x+1) (by linarith))
  unfold D
  rw [show Real.log x / x^k = Real.log x * (1/x^k) by ring]
  linarith only [h₁,h₂,hc x hx]

private lemma upper {k : ℕ} {p c : ℝ → ℝ}
    (hp : ∀ x, 0 < x → 0 ≤ Z p x)
    (hz : ∀ x : ℝ, 128 ≤ x → 1/x^k ≤ Z p x - Z p (x+1))
    (hc : ∀ x : ℝ, 128 ≤ x → (L x + 2/x^5) * Z p (x+1) ≤ Z c x - Z c (x+1))
    (x : ℝ) (hx : 128 ≤ x) :
    Real.log x / x^k ≤ D p c x - D p c (x+1) := by
  have h₁ := mul_le_mul_of_nonneg_left (hz x hx) (Real.log_nonneg (by linarith : 1 ≤ x))
  have h₂ := mul_le_mul_of_nonneg_right (log_step x hx).2 (hp (x+1) (by linarith))
  unfold D
  rw [show Real.log x / x^k = Real.log x * (1/x^k) by ring]
  linarith only [h₁,h₂,hc x hx]

private lemma log128 : Real.log 128 = 7 * Real.log 2 := by
  rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow]
  norm_num

private def p2 (t : ℝ) := 1 + t/2 + (4999/30000) * t^2
private def q2 (t : ℝ) := 1 + t/2 + (1667/10000) * t^2
private def r2 (t : ℝ) := 1 - (1001/12000) * t^2
private def s2 (t : ℝ) := 1 - (333/4000) * t^2

private lemma z2lo (x : ℝ) (hx : 128 ≤ x) :
    Z p2 x - Z p2 (x+1) ≤ 1 / x^2 := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p2
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma z2hi (x : ℝ) (hx : 128 ≤ x) :
    1 / x^2 ≤ Z q2 x - Z q2 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q2
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c2lo (x : ℝ) (hx : 128 ≤ x) :
    Z r2 x - Z r2 (x+1) ≤ (L x - 2/x^5) * Z p2 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p2 r2 L
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c2hi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * Z q2 (x+1) ≤ Z s2 x - Z s2 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q2 s2 L
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

theorem z2 :
    0.00784309703 ≤ (∑' n : ℕ, 1 / ((n:ℝ)+128)^2) ∧
    (∑' n : ℕ, 1 / ((n:ℝ)+128)^2) ≤ 0.00784309707 := by
  have h := enclose (f := fun x => 1/x^2)
    (zlim (p := p2) (by unfold p2; fun_prop))
    (zlim (p := q2) (by unfold q2; fun_prop))
    (fun x hx => by
      have : 0 < x := by linarith
      positivity)
    z2lo z2hi
  exact ⟨le_trans (by norm_num [Z,p2]) h.1, h.2.trans (by norm_num [Z,q2])⟩

theorem d2 :
    0.04586740438 ≤ (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^2) ∧
    (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^2) ≤ 0.04586740465 := by
  have h := enclose (f := fun x => Real.log x / x^2)
    (dlim (p := p2) (c := r2) (by unfold p2; fun_prop) (by unfold r2; fun_prop))
    (dlim (p := q2) (c := s2) (by unfold q2; fun_prop) (by unfold s2; fun_prop))
    (fun x hx => div_nonneg (Real.log_nonneg (by linarith)) (pow_nonneg (by linarith) _))
    (lower (fun x hx => by unfold Z p2; positivity) z2lo c2lo)
    (upper (fun x hx => by unfold Z q2; positivity) z2hi c2hi)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · norm_num [D,Z,p2,r2,log128]
    linarith only [Real.log_two_gt_d9]
  · norm_num [D,Z,q2,s2,log128]
    linarith only [Real.log_two_lt_d9]

private def p3 (t : ℝ) := t/2 + t^2/2 + (249/1000) * t^3
private def q3 (t : ℝ) := t/2 + t^2/2 + (251/1000) * t^3
private def r3 (t : ℝ) := t/4 - (253/3000) * t^3
private def s3 (t : ℝ) := t/4 - (247/3000) * t^3

private lemma z3lo (x : ℝ) (hx : 128 ≤ x) :
    Z p3 x - Z p3 (x+1) ≤ 1 / x^3 := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p3
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma z3hi (x : ℝ) (hx : 128 ≤ x) :
    1 / x^3 ≤ Z q3 x - Z q3 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q3
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c3lo (x : ℝ) (hx : 128 ≤ x) :
    Z r3 x - Z r3 (x+1) ≤ (L x - 2/x^5) * Z p3 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p3 r3 L
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c3hi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * Z q3 (x+1) ≤ Z s3 x - Z s3 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q3 s3 L
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

theorem z3 :
    0.00003075692 ≤ (∑' n : ℕ, 1 / ((n:ℝ)+128)^3) ∧
    (∑' n : ℕ, 1 / ((n:ℝ)+128)^3) ≤ 0.00003075694 := by
  have h := enclose (f := fun x => 1/x^3)
    (zlim (p := p3) (by unfold p3; fun_prop))
    (zlim (p := q3) (by unfold q3; fun_prop))
    (fun x hx => by
      have : 0 < x := by linarith
      positivity)
    z3lo z3hi
  exact ⟨le_trans (by norm_num [Z,p3]) h.1, h.2.trans (by norm_num [Z,q3])⟩

theorem d3 :
    0.00016449200 ≤ (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^3) ∧
    (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^3) ≤ 0.00016449205 := by
  have h := enclose (f := fun x => Real.log x / x^3)
    (dlim (p := p3) (c := r3) (by unfold p3; fun_prop) (by unfold r3; fun_prop))
    (dlim (p := q3) (c := s3) (by unfold q3; fun_prop) (by unfold s3; fun_prop))
    (fun x hx => div_nonneg (Real.log_nonneg (by linarith)) (pow_nonneg (by linarith) _))
    (lower (fun x hx => by unfold Z p3; positivity) z3lo c3lo)
    (upper (fun x hx => by unfold Z q3; positivity) z3hi c3hi)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · norm_num [D,Z,p3,r3,log128]
    linarith only [Real.log_two_gt_d9]
  · norm_num [D,Z,q3,s3,log128]
    linarith only [Real.log_two_lt_d9]

end ATail
end

noncomputable section
namespace ATail
open Filter Finset
open scoped Topology

/-- For a logarithmic square, the mixed coefficient involves the sum
of the logarithms at the two consecutive endpoints. -/
private def E (p r t : ℝ → ℝ) (x : ℝ) :=
  Real.log x ^ 2 * Z p x + 2 * (Real.log x * Z r x) + Z t x

private lemma elim0 {p r t : ℝ → ℝ} (hp : Continuous p) (hr : Continuous r)
    (ht : Continuous t) : Tendsto (E p r t) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hl2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have hp' := hl2.mul ((hp.tendsto 0).comp hi)
  have hr' := hl.mul ((hr.tendsto 0).comp hi)
  unfold E
  simpa [Z,div_eq_mul_inv,mul_assoc,Function.comp_def] using
    (hp'.add (hr'.const_mul 2)).add (zlim ht)

private lemma elower {k : ℕ} {p r t : ℝ → ℝ}
    (hp : ∀ x, 0 < x → 0 ≤ Z p x)
    (hr : ∀ x : ℝ, 128 ≤ x → 0 ≤ Z r x)
    (hz : ∀ x : ℝ, 128 ≤ x → Z p x - Z p (x+1) ≤ 1/x^k)
    (hc : ∀ x : ℝ, 128 ≤ x → Z r x - Z r (x+1) ≤ (L x - 2/x^5) * Z p (x+1))
    (ht : ∀ x : ℝ, 128 ≤ x → Z t x - Z t (x+1) ≤
        (L x - 2/x^5) * (Z r x + Z r (x+1)))
    (x : ℝ) (hx : 128 ≤ x) :
    E p r t x - E p r t (x+1) ≤ Real.log x ^ 2 / x^k := by
  have hδ := (log_step x hx).1
  have h₁ := mul_le_mul_of_nonneg_left (hz x hx) (sq_nonneg (Real.log x))
  have h₂ := mul_le_mul_of_nonneg_left
    ((hc x hx).trans (mul_le_mul_of_nonneg_right hδ (hp (x+1) (by linarith))))
    (add_nonneg (Real.log_nonneg (by linarith : 1 ≤ x))
      (Real.log_nonneg (by linarith : 1 ≤ x+1)))
  have h₃ := (ht x hx).trans (mul_le_mul_of_nonneg_right hδ
    (add_nonneg (hr x hx) (hr (x+1) (by linarith))))
  unfold E
  rw [show Real.log x ^ 2 / x^k = Real.log x ^ 2 * (1/x^k) by ring]
  linarith only [h₁,h₂,h₃]

private lemma eupper {k : ℕ} {p r t : ℝ → ℝ}
    (hp : ∀ x, 0 < x → 0 ≤ Z p x)
    (hr : ∀ x : ℝ, 128 ≤ x → 0 ≤ Z r x)
    (hz : ∀ x : ℝ, 128 ≤ x → 1/x^k ≤ Z p x - Z p (x+1))
    (hc : ∀ x : ℝ, 128 ≤ x → (L x + 2/x^5) * Z p (x+1) ≤ Z r x - Z r (x+1))
    (ht : ∀ x : ℝ, 128 ≤ x → (L x + 2/x^5) * (Z r x + Z r (x+1)) ≤
        Z t x - Z t (x+1))
    (x : ℝ) (hx : 128 ≤ x) :
    Real.log x ^ 2 / x^k ≤ E p r t x - E p r t (x+1) := by
  have hδ := (log_step x hx).2
  have h₁ := mul_le_mul_of_nonneg_left (hz x hx) (sq_nonneg (Real.log x))
  have h₂ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hδ (hp (x+1) (by linarith))).trans (hc x hx))
    (add_nonneg (Real.log_nonneg (by linarith : 1 ≤ x))
      (Real.log_nonneg (by linarith : 1 ≤ x+1)))
  have h₃ := (mul_le_mul_of_nonneg_right hδ
    (add_nonneg (hr x hx) (hr (x+1) (by linarith)))).trans (ht x hx)
  unfold E
  rw [show Real.log x ^ 2 / x^k = Real.log x ^ 2 * (1/x^k) by ring]
  linarith only [h₁,h₂,h₃]

private lemma log2sqlo : (0.6931471803:ℝ)^2 ≤ Real.log 2 ^ 2 :=
  pow_le_pow_left₀ (by norm_num) Real.log_two_gt_d9.le 2

private lemma log2sqhi : Real.log 2 ^ 2 ≤ (0.6931471808:ℝ)^2 :=
  pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) Real.log_two_lt_d9.le 2

private def p2m (t : ℝ) := 1 + t/2 + (13333/80000) * t^2
private def q2m (t : ℝ) := 1 + t/2 + (40001/240000) * t^2
private def r2m (t : ℝ) := 1 - (469/5625) * t^2
private def s2m (t : ℝ) := 1 - (937/11250) * t^2

private lemma z2mlo (x : ℝ) (hx : 128 ≤ x) :
    Z p2m x - Z p2m (x+1) ≤ 1 / x^2 := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p2m
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma z2mhi (x : ℝ) (hx : 128 ≤ x) :
    1 / x^2 ≤ Z q2m x - Z q2m (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q2m
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c2mlo (x : ℝ) (hx : 128 ≤ x) :
    Z r2m x - Z r2m (x+1) ≤ (L x - 2/x^5) * Z p2m (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p2m r2m L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c2mhi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * Z q2m (x+1) ≤ Z s2m x - Z s2m (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q2m s2m L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private def t2 (t : ℝ) := 2 - t^2/8000
private def u2 (t : ℝ) := 2 + t^2/8000

private lemma r2mpos (x : ℝ) (hx : 128 ≤ x) : 0 ≤ Z r2m x := by
  have hx0 : 0 < x := by linarith
  unfold Z r2m
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma s2mpos (x : ℝ) (hx : 128 ≤ x) : 0 ≤ Z s2m x := by
  have hx0 : 0 < x := by linarith
  unfold Z s2m
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma t2lo (x : ℝ) (hx : 128 ≤ x) :
    Z t2 x - Z t2 (x+1) ≤ (L x - 2/x^5) * (Z r2m x + Z r2m (x+1)) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z t2 r2m L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma t2hi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * (Z s2m x + Z s2m (x+1)) ≤ Z u2 x - Z u2 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z u2 s2m L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

theorem e2 :
    0.27608132800 ≤ (∑' n : ℕ, Real.log ((n:ℝ)+128)^2 / ((n:ℝ)+128)^2) ∧
    (∑' n : ℕ, Real.log ((n:ℝ)+128)^2 / ((n:ℝ)+128)^2) ≤ 0.27608132895 := by
  have h := enclose (f := fun x => Real.log x ^ 2 / x^2)
    (elim0 (p := p2m) (r := r2m) (t := t2)
      (by unfold p2m; fun_prop) (by unfold r2m; fun_prop) (by unfold t2; fun_prop))
    (elim0 (p := q2m) (r := s2m) (t := u2)
      (by unfold q2m; fun_prop) (by unfold s2m; fun_prop) (by unfold u2; fun_prop))
    (fun x hx => div_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))
    (elower (fun x hx => by unfold Z p2m; positivity) r2mpos z2mlo c2mlo t2lo)
    (eupper (fun x hx => by unfold Z q2m; positivity) s2mpos z2mhi c2mhi t2hi)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · norm_num [E,Z,p2m,r2m,t2,log128]
    linarith only [Real.log_two_gt_d9, log2sqlo]
  · norm_num [E,Z,q2m,s2m,u2,log128]
    linarith only [Real.log_two_lt_d9, log2sqhi]

private def t3 (t : ℝ) := t/4 - t^3/500
private def u3 (t : ℝ) := t/4 + t^3/500

private lemma r3pos (x : ℝ) (hx : 128 ≤ x) : 0 ≤ Z r3 x := by
  have hx0 : 0 < x := by linarith
  unfold Z r3
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma s3pos (x : ℝ) (hx : 128 ≤ x) : 0 ≤ Z s3 x := by
  have hx0 : 0 < x := by linarith
  unfold Z s3
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma t3lo (x : ℝ) (hx : 128 ≤ x) :
    Z t3 x - Z t3 (x+1) ≤ (L x - 2/x^5) * (Z r3 x + Z r3 (x+1)) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z t3 r3 L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma t3hi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * (Z s3 x + Z s3 (x+1)) ≤ Z u3 x - Z u3 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z u3 s3 L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

theorem e3 :
    0.00088741353 ≤ (∑' n : ℕ, Real.log ((n:ℝ)+128)^2 / ((n:ℝ)+128)^3) ∧
    (∑' n : ℕ, Real.log ((n:ℝ)+128)^2 / ((n:ℝ)+128)^3) ≤ 0.00088741381 := by
  have h := enclose (f := fun x => Real.log x ^ 2 / x^3)
    (elim0 (p := p3) (r := r3) (t := t3)
      (by unfold p3; fun_prop) (by unfold r3; fun_prop) (by unfold t3; fun_prop))
    (elim0 (p := q3) (r := s3) (t := u3)
      (by unfold q3; fun_prop) (by unfold s3; fun_prop) (by unfold u3; fun_prop))
    (fun x hx => div_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))
    (elower (fun x hx => by unfold Z p3; positivity) r3pos z3lo c3lo t3lo)
    (eupper (fun x hx => by unfold Z q3; positivity) s3pos z3hi c3hi t3hi)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · norm_num [E,Z,p3,r3,t3,log128]
    linarith only [Real.log_two_gt_d9, log2sqlo]
  · norm_num [E,Z,q3,s3,u3,log128]
    linarith only [Real.log_two_lt_d9, log2sqhi]

private def p4 (t : ℝ) := t^2/3 + t^3/2 + (97/300) * t^4
private def q4 (t : ℝ) := t^2/3 + t^3/2 + (103/300) * t^4
private def r4 (t : ℝ) := t^2/9 - (7/75) * t^4
private def s4 (t : ℝ) := t^2/9 - (11/150) * t^4

private lemma z4lo (x : ℝ) (hx : 128 ≤ x) :
    Z p4 x - Z p4 (x+1) ≤ 1 / x^4 := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p4
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma z4hi (x : ℝ) (hx : 128 ≤ x) :
    1 / x^4 ≤ Z q4 x - Z q4 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q4
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c4lo (x : ℝ) (hx : 128 ≤ x) :
    Z r4 x - Z r4 (x+1) ≤ (L x - 2/x^5) * Z p4 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p4 r4 L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c4hi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * Z q4 (x+1) ≤ Z s4 x - Z s4 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q4 s4 L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

theorem z4 :
    0.000000160817 ≤ (∑' n : ℕ, 1 / ((n:ℝ)+128)^4) ∧
    (∑' n : ℕ, 1 / ((n:ℝ)+128)^4) ≤ 0.000000160819 := by
  have h := enclose (f := fun x => 1/x^4)
    (zlim (p := p4) (by unfold p4; fun_prop))
    (zlim (p := q4) (by unfold q4; fun_prop))
    (fun x hx => by
      have : 0 < x := by linarith
      positivity)
    z4lo z4hi
  exact ⟨le_trans (by norm_num [Z,p4]) h.1, h.2.trans (by norm_num [Z,q4])⟩

theorem d4 :
    0.000000833271 ≤ (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^4) ∧
    (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^4) ≤ 0.000000833276 := by
  have h := enclose (f := fun x => Real.log x / x^4)
    (dlim (p := p4) (c := r4) (by unfold p4; fun_prop) (by unfold r4; fun_prop))
    (dlim (p := q4) (c := s4) (by unfold q4; fun_prop) (by unfold s4; fun_prop))
    (fun x hx => div_nonneg (Real.log_nonneg (by linarith)) (pow_nonneg (by linarith) _))
    (lower (fun x hx => by unfold Z p4; positivity) z4lo c4lo)
    (upper (fun x hx => by unfold Z q4; positivity) z4hi c4hi)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · norm_num [D,Z,p4,r4,log128]
    linarith only [Real.log_two_gt_d9]
  · norm_num [D,Z,q4,s4,log128]
    linarith only [Real.log_two_lt_d9]

private def t4 (t : ℝ) := 2*t^2/27 - t^4/100
private def u4 (t : ℝ) := 2*t^2/27 + t^4/100

private lemma r4pos (x : ℝ) (hx : 128 ≤ x) : 0 ≤ Z r4 x := by
  have hx0 : 0 < x := by linarith
  unfold Z r4
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma s4pos (x : ℝ) (hx : 128 ≤ x) : 0 ≤ Z s4 x := by
  have hx0 : 0 < x := by linarith
  unfold Z s4
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma t4lo (x : ℝ) (hx : 128 ≤ x) :
    Z t4 x - Z t4 (x+1) ≤ (L x - 2/x^5) * (Z r4 x + Z r4 (x+1)) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z t4 r4 L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma t4hi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * (Z s4 x + Z s4 (x+1)) ≤ Z u4 x - Z u4 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z u4 s4 L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

theorem e4 :
    0.00000433543 ≤ (∑' n : ℕ, Real.log ((n:ℝ)+128)^2 / ((n:ℝ)+128)^4) ∧
    (∑' n : ℕ, Real.log ((n:ℝ)+128)^2 / ((n:ℝ)+128)^4) ≤ 0.00000433546 := by
  have h := enclose (f := fun x => Real.log x ^ 2 / x^4)
    (elim0 (p := p4) (r := r4) (t := t4)
      (by unfold p4; fun_prop) (by unfold r4; fun_prop) (by unfold t4; fun_prop))
    (elim0 (p := q4) (r := s4) (t := u4)
      (by unfold q4; fun_prop) (by unfold s4; fun_prop) (by unfold u4; fun_prop))
    (fun x hx => div_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))
    (elower (fun x hx => by unfold Z p4; positivity) r4pos z4lo c4lo t4lo)
    (eupper (fun x hx => by unfold Z q4; positivity) s4pos z4hi c4hi t4hi)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · norm_num [E,Z,p4,r4,t4,log128]
    linarith only [Real.log_two_gt_d9, log2sqlo]
  · norm_num [E,Z,q4,s4,u4,log128]
    linarith only [Real.log_two_lt_d9, log2sqhi]

private def p5 (t : ℝ) := t^3/4 + t^4/2 + (61/150) * t^5
private def q5 (t : ℝ) := t^3/4 + t^4/2 + (32/75) * t^5
private def r5 (t : ℝ) := t^3/16 - (7/75) * t^5
private def s5 (t : ℝ) := t^3/16 - (11/150) * t^5

private lemma z5lo (x : ℝ) (hx : 128 ≤ x) :
    Z p5 x - Z p5 (x+1) ≤ 1 / x^5 := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p5
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma z5hi (x : ℝ) (hx : 128 ≤ x) :
    1 / x^5 ≤ Z q5 x - Z q5 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q5
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c5lo (x : ℝ) (hx : 128 ≤ x) :
    Z r5 x - Z r5 (x+1) ≤ (L x - 2/x^5) * Z p5 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p5 r5 L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c5hi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * Z q5 (x+1) ≤ Z s5 x - Z s5 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q5 s5 L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

theorem z5 :
    0.000000000945 ≤ (∑' n : ℕ, 1 / ((n:ℝ)+128)^5) ∧
    (∑' n : ℕ, 1 / ((n:ℝ)+128)^5) ≤ 0.000000000946 := by
  have h := enclose (f := fun x => 1/x^5)
    (zlim (p := p5) (by unfold p5; fun_prop))
    (zlim (p := q5) (by unfold q5; fun_prop))
    (fun x hx => by
      have : 0 < x := by linarith
      positivity)
    z5lo z5hi
  exact ⟨le_trans (by norm_num [Z,p5]) h.1, h.2.trans (by norm_num [Z,q5])⟩

theorem d5 :
    0.000000004822 ≤ (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^5) ∧
    (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^5) ≤ 0.000000004823 := by
  have h := enclose (f := fun x => Real.log x / x^5)
    (dlim (p := p5) (c := r5) (by unfold p5; fun_prop) (by unfold r5; fun_prop))
    (dlim (p := q5) (c := s5) (by unfold q5; fun_prop) (by unfold s5; fun_prop))
    (fun x hx => div_nonneg (Real.log_nonneg (by linarith)) (pow_nonneg (by linarith) _))
    (lower (fun x hx => by unfold Z p5; positivity) z5lo c5lo)
    (upper (fun x hx => by unfold Z q5; positivity) z5hi c5hi)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · norm_num [D,Z,p5,r5,log128]
    linarith only [Real.log_two_gt_d9]
  · norm_num [D,Z,q5,s5,log128]
    linarith only [Real.log_two_lt_d9]

private def t5 (t : ℝ) := t^3/32 - t^5/100
private def u5 (t : ℝ) := t^3/32 + t^5/100

private lemma r5pos (x : ℝ) (hx : 128 ≤ x) : 0 ≤ Z r5 x := by
  have hx0 : 0 < x := by linarith
  unfold Z r5
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma s5pos (x : ℝ) (hx : 128 ≤ x) : 0 ≤ Z s5 x := by
  have hx0 : 0 < x := by linarith
  unfold Z s5
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma t5lo (x : ℝ) (hx : 128 ≤ x) :
    Z t5 x - Z t5 (x+1) ≤ (L x - 2/x^5) * (Z r5 x + Z r5 (x+1)) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z t5 r5 L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma t5hi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * (Z s5 x + Z s5 (x+1)) ≤ Z u5 x - Z u5 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z u5 s5 L
  field_simp
  ring_nf
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

theorem e5 :
    0.000000024645 ≤ (∑' n : ℕ, Real.log ((n:ℝ)+128)^2 / ((n:ℝ)+128)^5) ∧
    (∑' n : ℕ, Real.log ((n:ℝ)+128)^2 / ((n:ℝ)+128)^5) ≤ 0.000000024646 := by
  have h := enclose (f := fun x => Real.log x ^ 2 / x^5)
    (elim0 (p := p5) (r := r5) (t := t5)
      (by unfold p5; fun_prop) (by unfold r5; fun_prop) (by unfold t5; fun_prop))
    (elim0 (p := q5) (r := s5) (t := u5)
      (by unfold q5; fun_prop) (by unfold s5; fun_prop) (by unfold u5; fun_prop))
    (fun x hx => div_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))
    (elower (fun x hx => by unfold Z p5; positivity) r5pos z5lo c5lo t5lo)
    (eupper (fun x hx => by unfold Z q5; positivity) s5pos z5hi c5hi t5hi)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · norm_num [E,Z,p5,r5,t5,log128]
    linarith only [Real.log_two_gt_d9, log2sqlo]
  · norm_num [E,Z,q5,s5,u5,log128]
    linarith only [Real.log_two_lt_d9, log2sqhi]

end ATail
end

namespace AGamma

open Filter Topology

private noncomputable def adjust (x : ℝ) := 1/(2*x) - 1/(12*x^2)
private noncomputable def error (x : ℝ) := 1/(48*x^4)
private noncomputable def upper (n : ℕ) := (harmonic n : ℝ) - Real.log n - adjust n
private noncomputable def lower (n : ℕ) := upper n - error n

/-- Two terms of the odd logarithm series suffice after taking a first difference. -/
private lemma log_bounds {x : ℝ} (hx : 0 < x) :
    2 * (1/(2*x+1) + (1/(2*x+1))^3/3) ≤ Real.log (x+1) - Real.log x ∧
    Real.log (x+1) - Real.log x ≤ 2 * (1/(2*x+1) + (1/(2*x+1))^3/3)
      + 1/(2*x*(x+1)*(2*x+1)^3) := by
  let t := 1/(2*x+1)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := by
    unfold t
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hl := Real.sum_range_le_log_div ht.le ht1 2
  have hu := Real.sum_range_sub_log_div_le (by rwa [abs_of_pos ht] : |t| < 1) 2
  have e : (1+t)/(1-t) = (x+1)/x := by
    rw [div_eq_div_iff (sub_pos.mpr ht1).ne' hx.ne']
    unfold t
    field_simp
    ring
  rw [e, Real.log_div (by positivity) hx.ne'] at hl hu
  rw [abs_of_pos ht] at hu
  norm_num [Finset.sum_range_succ] at hl hu
  have hne : 0 < 1-t^2 := by nlinarith
  have he : 2 * (t^5/(1-t^2)) = 1/(2*x*(x+1)*(2*x+1)^3) := by
    rw [← mul_div_assoc, div_eq_div_iff hne.ne' (by positivity)]
    unfold t
    field_simp
    ring
  change 2 * (t + t^3/3) ≤ _ ∧ _ ≤ 2 * (t + t^3/3) + _
  constructor
  · linarith only [hl]
  · linarith only [he,(abs_le.mp hu).2]

set_option maxHeartbeats 1000000 in
private lemma step {n : ℕ} (hn : 1 ≤ n) :
    upper (n+1) ≤ upper n ∧ lower n ≤ lower (n+1) := by
  let x := (n : ℝ)
  have hx : 0 < x := by unfold x; exact_mod_cast (show 0 < n from hn)
  let c := 2 * (1/(2*x+1) + (1/(2*x+1))^3/3)
  let d := 1/(2*x*(x+1)*(2*x+1)^3)
  have hlog : c ≤ Real.log (x+1) - Real.log x ∧ Real.log (x+1) - Real.log x ≤ c+d :=
    log_bounds hx
  have hu : 0 ≤ c - 1/(x+1) - adjust x + adjust (x+1) := by
    have he : c - 1/(x+1) - adjust x + adjust (x+1) =
        (2*x^2 + 2*x + 1)/(12*x^2*(x+1)^2*(2*x+1)^3) := by
      unfold c adjust
      field_simp
      ring
    rw [he]
    positivity
  have hl : 0 ≤ error x - error (x+1) - (c + d - 1/(x+1) - adjust x + adjust (x+1)) := by
    have he : error x - error (x+1) - (c + d - 1/(x+1) - adjust x + adjust (x+1)) =
        (28*x^4 + 56*x^3 + 38*x^2 + 10*x + 1)/(48*x^4*(x+1)^4*(2*x+1)^3) := by
      unfold c d adjust error
      field_simp
      ring
    rw [he]
    positivity
  have ha : upper (n+1) = (harmonic n : ℝ) + 1/(x+1) - Real.log (x+1) - adjust (x+1) := by
    unfold upper x
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one, one_div]
  unfold lower
  rw [ha, Nat.cast_add_one]
  change (harmonic n : ℝ) + 1/(x+1) - Real.log (x+1) - adjust (x+1) ≤
    (harmonic n : ℝ) - Real.log x - adjust x ∧
    (harmonic n : ℝ) - Real.log x - adjust x - error x ≤
      (harmonic n : ℝ) + 1/(x+1) - Real.log (x+1) - adjust (x+1) - error (x+1)
  exact ⟨by linarith only [hu,hlog.1], by linarith only [hl,hlog.2]⟩

private lemma bracket {k : ℕ} (hk : 1 ≤ k) :
    lower k ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ upper k := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop := by
    simpa only [sq] using h.atTop_mul_atTop₀ h
  have h4 : Tendsto (fun n : ℕ => (n:ℝ)^4) atTop atTop := by
    simpa only [← pow_add] using h2.atTop_mul_atTop₀ h2
  have hu : Tendsto upper atTop (𝓝 Real.eulerMascheroniConstant) := by
    have ha := (h.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_div_atTop 1
    have hb := (h2.const_mul_atTop (by norm_num : (0:ℝ) < 12)).const_div_atTop 1
    simpa only [sub_zero] using! Real.tendsto_harmonic_sub_log.sub (ha.sub hb)
  have hl : Tendsto lower atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hc := (h4.const_mul_atTop (by norm_num : (0:ℝ) < 48)).const_div_atTop 1
    simpa only [sub_zero] using! hu.sub hc
  have hlm : MonotoneOn lower {n | 1 ≤ n} :=
    monotoneOn_nat_Ici_of_le_succ (fun _ hn => (step hn).2)
  have hum : AntitoneOn upper {n | 1 ≤ n} :=
    antitoneOn_nat_Ici_of_succ_le (fun _ hn => (step hn).1)
  exact ⟨ge_of_tendsto hl ((eventually_ge_atTop k).mono fun _ hn => hlm hk (hk.trans hn) hn),
    le_of_tendsto hu ((eventually_ge_atTop k).mono fun _ hn => hum hk (hk.trans hn) hn)⟩

set_option maxHeartbeats 1000000 in
theorem bounds :
    0.57721566 ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ 0.57721567 := by
  have hh : (harmonic 64 : ℝ) = 623171679694215690971693339/131362987122535807501262400 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog : Real.log (64:ℝ) = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hl,hu⟩ := bracket (by decide : 1 ≤ (64:ℕ))
  unfold lower upper adjust error at hl
  unfold upper adjust at hu
  push_cast at hl hu
  rw [hh,hlog] at hl hu
  exact ⟨by linarith only [hl,Real.log_two_lt_d9], by linarith only [hu,Real.log_two_gt_d9]⟩

end AGamma

namespace APrime
open AFinite Finset LL_S106SplitDecomp93

theorem splitZ (k : ℕ) (hk : 2 ≤ k) :
    Z k = (invSum k : ℝ) + ∑' n : ℕ, 1/((n:ℝ)+128)^k := by
  rw [inv_cast]
  simpa only [Z,Nat.cast_add,Nat.cast_ofNat] using
    ((summable_Z k hk).sum_add_tsum_nat_add 128).symm

theorem splitD (k : ℕ) (hk : 2 ≤ k) :
    D k = (∑ n ∈ range 128, Real.log n/(n:ℝ)^k) +
        ∑' n : ℕ, Real.log ((n:ℝ)+128)/((n:ℝ)+128)^k := by
  simpa only [D,Nat.cast_add,Nat.cast_ofNat] using
    ((summable_D k hk).sum_add_tsum_nat_add 128).symm

theorem twoZ : 1.644934066 ≤ Z 2 ∧ Z 2 ≤ 1.644934068 := by
  rw [splitZ 2 le_rfl]
  have h := Rat.cast_le (K:=ℝ) |>.mpr ztwo.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr ztwo.2
  norm_num at h j
  constructor <;> linarith only [h,j,ATail.z2.1,ATail.z2.2]

theorem threeZ : 1.202056902 ≤ Z 3 ∧ Z 3 ≤ 1.202056904 := by
  rw [splitZ 3 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr zthree.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr zthree.2
  norm_num at h j
  constructor <;> linarith only [h,j,ATail.z3.1,ATail.z3.2]

theorem twoD : 0.937548253 ≤ D 2 ∧ D 2 ≤ 0.937548256 := by
  rw [splitD 2 le_rfl]
  have h := Rat.cast_le (K:=ℝ) |>.mpr dtwo.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr dtwo.2
  norm_num at h j
  constructor <;> linarith only [h,j,(log_compare 2).1,(log_compare 2).2,ATail.d2.1,ATail.d2.2]

theorem threeD : 0.198126241 ≤ D 3 ∧ D 3 ≤ 0.198126244 := by
  rw [splitD 3 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr dthree.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr dthree.2
  norm_num at h j
  constructor <;> linarith only [h,j,(log_compare 3).1,(log_compare 3).2,ATail.d3.1,ATail.d3.2]

theorem twoF : 0.569960991 ≤ F 2 ∧ F 2 ≤ 0.569960995 := by
  have hp : 0 < Z 2 := by linarith [twoZ.1]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [identity 2 le_rfl,twoD.1,twoD.2,twoZ.1,twoZ.2]

theorem threeF : 0.164822680 ≤ F 3 ∧ F 3 ≤ 0.164822684 := by
  have hp : 0 < Z 3 := by linarith [threeZ.1]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [identity 3 (by decide),threeD.1,threeD.2,threeZ.1,threeZ.2]

-- Extract the p^(-2) and p^(-3) contributions with all their multiples.
-- The remaining prime sum has a fifth-power denominator.
lemma A0_eq : A0 = F 2 + F 3 + ∑' p, rem p := by
  have h₂ := summable_F 2 le_rfl
  have h₃ := summable_F 3 (by decide)
  unfold F A0
  rw [← h₂.tsum_add h₃, ← (h₂.add h₃).tsum_add correction.1]
  apply tsum_congr
  intro p
  unfold rem
  split_ifs with hp
  · have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : 0 < (p:ℝ) - 1 := by linarith
    have h2 : 0 < (p:ℝ)^2 - 1 := by nlinarith
    have h3 : 0 < (p:ℝ)^3 - 1 := by nlinarith [pow_le_pow_left₀ (by norm_num) h 3]
    have hp0 : 0 < (p:ℝ) := by linarith
    field_simp
    ring
  · simp

theorem A0_bounds : 0.755366605 ≤ A0 ∧ A0 ≤ 0.755366639 := by
  rw [A0_eq]
  constructor <;> linarith only [twoF.1,twoF.2,threeF.1,threeF.2,correction.2.1,correction.2.2]

theorem A3_bounds : 6.02347624 ≤ A3 ∧ A3 ≤ 6.02347642 := by
  unfold A3 A1
  constructor <;> linarith only [A0_bounds.1,A0_bounds.2,AGamma.bounds.1,AGamma.bounds.2,
    Real.log_two_gt_d9,Real.log_two_lt_d9]

end APrime

namespace AFinite
open LL_S106SplitDecomp93 Finset

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

def sqSum (f : ℕ → ℚ) (k : ℕ) := sumQ (fun n => f n ^ 2 / (n:ℚ)^k) 128

lemma highLog : Lsum 127 ≤ 11.67931016005 := by
  have h : logSum hi 1 ≤ 1167931016005 / 10^11 := by decide +kernel
  have h' := Rat.cast_le (K:=ℝ) |>.mpr h
  have m := (log_compare 1).2.trans h'
  have hset : range 128 = insert 0 (Icc 1 127) := by
    ext n
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [hset,sum_insert (by simp)] at m
  norm_num only [Nat.cast_zero, Real.log_zero, zero_div, zero_add, pow_one,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] at m
  unfold Lsum
  linarith only [m]

lemma sq_compare (k : ℕ) :
    (sqSum lo k : ℝ) ≤ ∑ n ∈ range 128, (Real.log n)^2 / (n:ℝ)^k ∧
    ∑ n ∈ range 128, (Real.log n)^2 / (n:ℝ)^k ≤ (sqSum hi k : ℝ) := by
  have hlo : ∀ n : Fin 128, 0 ≤ lo n.val := by decide +kernel
  have hn (n : ℕ) (h : n ∈ range 128) : 0 ≤ (lo n : ℝ) := by
    exact_mod_cast (show 0 ≤ lo n from hlo ⟨n,mem_range.mp h⟩)
  unfold sqSum
  rw [sum_cast,sum_cast]
  push_cast
  exact ⟨sum_le_sum fun i h => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hn i h) (log_bounds i).1 2) (by positivity),
    sum_le_sum fun i h => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ ((hn i h).trans (log_bounds i).1) (log_bounds i).2 2) (by positivity)⟩

theorem finiteZ4 : 10823230728 / 10^10 ≤ invSum 4 ∧ invSum 4 ≤ 10823230729 / 10^10 := by decide +kernel
theorem finiteZ5 : 10369277541 / 10^10 ≤ invSum 5 ∧ invSum 5 ≤ 10369277542 / 10^10 := by decide +kernel
theorem finiteD4 : logSum hi 4 ≤ 689104327 / 10^10 := by decide +kernel
theorem finiteD5 : 285737756 / 10^10 ≤ logSum lo 5 := by decide +kernel
theorem finiteE2 : sqSum hi 2 ≤ 17131989059 / 10^10 := by decide +kernel
theorem finiteE3 : sqSum hi 3 ≤ 2388595037 / 10^10 := by decide +kernel
theorem finiteE4 : 650538259 / 10^10 ≤ sqSum lo 4 := by decide +kernel
theorem finiteE5 : sqSum hi 5 ≤ 2373132015 / 10^11 := by decide +kernel

end AFinite

namespace AStiel

noncomputable section

private def f (x : ℝ) := Real.log x / x
private def f1 (x : ℝ) := (1 - Real.log x) / x^2
private def f2 (x : ℝ) := (2 * Real.log x - 3) / x^3
private def f3 (x : ℝ) := (11 - 6 * Real.log x) / x^4
private def f4 (x : ℝ) := (24 * Real.log x - 50) / x^5

private lemma df {x : ℝ} (hx : 0 < x) : HasDerivAt f (f1 x) x := by
  have h := hasDerivAt_id' x
  convert! (h.log hx.ne').div h hx.ne' using 1
  unfold f1
  field_simp

private lemma df1 {x : ℝ} (hx : 0 < x) : HasDerivAt f1 (f2 x) x := by
  have h := hasDerivAt_id' x
  convert! ((h.log hx.ne').const_sub 1).div (h.pow 2) (pow_ne_zero 2 hx.ne') using 1
  unfold f2
  norm_num
  field_simp
  ring

private lemma df2 {x : ℝ} (hx : 0 < x) : HasDerivAt f2 (f3 x) x := by
  have h := hasDerivAt_id' x
  convert! (((h.log hx.ne').const_mul 2).sub_const 3).div (h.pow 3) (pow_ne_zero 3 hx.ne') using 1
  unfold f3
  norm_num
  field_simp
  ring

private lemma df3 {x : ℝ} (hx : 0 < x) : HasDerivAt f3 (f4 x) x := by
  have h := hasDerivAt_id' x
  convert! (((h.log hx.ne').const_mul 6).const_sub 11).div (h.pow 4) (pow_ne_zero 4 hx.ne') using 1
  unfold f4
  norm_num
  field_simp
  ring

private lemma dlog {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.log t ^ 2) (2 * f x) x := by
  convert! (((hasDerivAt_id' x).log hx.ne').pow 2) using 1
  unfold f
  norm_num
  ring

private def w (a x : ℝ) := (x-a) * (1 - (x-a))
private def v (a x : ℝ) := 1 - 2 * (x-a)

private lemma dw (a x : ℝ) : HasDerivAt (w a) (v a x) x := by
  have h := (hasDerivAt_id' x).sub_const a
  convert! h.mul (h.const_sub 1) using 1
  unfold v
  ring

private lemma dv (a x : ℝ) : HasDerivAt (v a) (-2) x := by
  simpa only [mul_one] using! ((((hasDerivAt_id' x).sub_const a).const_mul 2).const_sub 1)

/-- Primitives for the ordinary and the corrected trapezoid error, scaled
by 2 and 24 respectively. Both kernels vanish at the two endpoints. -/
private def K2 (a x : ℝ) :=
  w a x * f1 x - v a x * f x - Real.log x ^ 2

private def K4 (a x : ℝ) :=
  w a x ^ 2 * f3 x - 2 * w a x * v a x * f2 x +
    (2 - 12 * w a x) * f1 x + 12 * v a x * f x + 12 * Real.log x ^ 2

private lemma dK2 (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (K2 a) (w a x * f2 x) x := by
  convert! (((dw a x).mul (df1 hx)).sub ((dv a x).mul (df hx))).sub (dlog hx) using 1
  ring

private lemma dK4 (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (K4 a) (w a x ^ 2 * f4 x) x := by
  have h1 := ((dw a x).pow 2).mul (df3 hx)
  have h2 := (((dw a x).const_mul 2).mul (dv a x)).mul (df2 hx)
  have h3 := (((dw a x).const_mul 12).const_sub 2).mul (df1 hx)
  have h4 := ((dv a x).const_mul 12).mul (df hx)
  convert! ((((h1.sub h2).add h3).add h4).add ((dlog hx).const_mul 12)) using 1
  norm_num [w,v]
  ring

private lemma rise {F G : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t ∈ Set.Icc a (a+1), HasDerivAt F (G t) t)
    (hn : ∀ t ∈ Set.Icc a (a+1), 0 ≤ G t) :
    F a ≤ F (a+1) := by
  have hc : ContinuousOn F (Set.Icc a (a+1)) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F G (by linarith : a < a+1) hc
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  rw [add_sub_cancel_left,div_one] at he
  linarith only [he,hn x (Set.Ioo_subset_Icc_self hx)]

open LL_S106SplitDecomp93 Finset

private def major (n : ℕ) := cseq n - f1 n / 12

private lemma cseq_eq (n : ℕ) : cseq n = Lsum n - Real.log n ^ 2 / 2 - f n / 2 := by
  rw [cseq,f,mul_comm (2:ℝ) (n:ℝ), ← div_div]

private lemma lsum_add (n : ℕ) : Lsum (n+1) = Lsum n + f (n+1) := by
  unfold Lsum f
  rw [sum_Icc_succ_top (show 1 ≤ n+1 by omega), Nat.cast_add_one]

private lemma growing : MonotoneOn cseq {n | 5 ≤ n} := by
  apply monotoneOn_nat_Ici_of_le_succ
  intro n hn
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := rise (F := K2 n) (G := fun x => w n x * f2 x) (a := n)
    (fun x h => dK2 n (by linarith [h.1])) (by
      rintro x ⟨hl,hr⟩
      have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 5) (hn'.trans hl)
      have hx : 0 < x := by linarith
      unfold w f2
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (div_nonneg (by linarith [Real.log_five_gt_d9]) (by positivity)))
  have he : K2 n (n+1) - K2 n n = 2 * (cseq (n+1) - cseq n) := by
    rw [cseq_eq,cseq_eq,lsum_add,Nat.cast_add_one]
    unfold K2 w v
    ring
  linarith only [hp,he]

private lemma falling : AntitoneOn major {n | 128 ≤ n} := by
  apply antitoneOn_nat_Ici_of_succ_le
  intro n hn
  have hn' : 128 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := rise (F := K4 n) (G := fun x => w n x ^ 2 * f4 x) (a := n)
    (fun x h => dK4 n (by linarith [h.1])) (by
      rintro x ⟨hl,hr⟩
      have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 3^2) (by linarith : 3^2 ≤ x)
      rw [Real.log_pow] at hlog
      norm_num at hlog
      have hx : 0 < x := by linarith
      unfold f4
      exact mul_nonneg (sq_nonneg _) (div_nonneg
        (by linarith [Real.log_three_gt_d9]) (by positivity)))
  have he : K4 n (n+1) - K4 n n = 24 * (major n - major (n+1)) := by
    unfold major
    rw [cseq_eq,cseq_eq,lsum_add,Nat.cast_add_one]
    unfold K4 w v
    ring
  linarith only [hp,he]

private lemma log128 : 4.8520302632 ≤ Real.log 128 := by
  rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow]
  norm_num
  linarith only [(abs_le.mp Real.log_two_near_10).1]

private lemma anchor (h : Lsum 127 ≤ 11.67931016005) :
    major 128 ≤ -0.07281584 := by
  have hL : Lsum 128 = Lsum 127 + Real.log 128 / 128 := by
    have he := lsum_add 127
    norm_num [f] at he
    exact he
  unfold major cseq f1
  rw [hL]
  norm_num
  nlinarith only [h,log128,sq_nonneg (Real.log 128 - 4.8520302632)]

private lemma early {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 4) :
    cseq n - 1 / (10 * (n:ℝ)) ≤ -0.07281584 := by
  have h2 : Icc 1 (2:ℕ) = {1,2} := by decide
  have h3 : Icc 1 (3:ℕ) = {1,2,3} := by decide
  have h4 : Icc 1 (4:ℕ) = {1,2,3,4} := by decide
  interval_cases n <;> norm_num [cseq,Lsum,h2,h3,h4,Real.log_four_eq] <;>
    nlinarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
      Real.log_three_gt_d9, Real.log_three_lt_d9,
      sq_nonneg (Real.log 2 - 0.69), sq_nonneg (Real.log 3 - 1.09)]

theorem upper (h : LL_S106SplitDecomp93.Lsum 127 ≤ 11.67931016005) :
    LL_S106SplitDecomp93.stieltjes1 ≤ -0.07281584 := by
  unfold stieltjes1
  apply ciSup_le
  intro j
  unfold gamma1Seq
  rw [← show ((j+2:ℕ):ℝ) = (j:ℝ)+2 by simp]
  let n := j + 2
  change cseq n - 1/(10*(n:ℝ)) ≤ _
  have hn : 2 ≤ n := by unfold n; omega
  by_cases h4 : n ≤ 4
  · exact early hn h4
  refine (sub_le_self _ (by positivity)).trans ?_
  have hle (m : ℕ) (hm : 128 ≤ m) : cseq m ≤ major m := by
    have hm' : (128:ℝ) ≤ m := by exact_mod_cast hm
    have hl := Real.log_le_log (by norm_num) hm'
    have hneg : f1 m / 12 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith [log128]) (sq_nonneg _)) (by norm_num)
    unfold major
    linarith only [hneg]
  refine le_trans ?_ (anchor h)
  rcases le_total n 128 with hn'|hn'
  · have hn5 : 5 ≤ n := by omega
    exact (growing hn5 (by change 5 ≤ 128; decide) hn').trans (hle _ le_rfl)
  · exact (hle _ hn').trans (falling (by change 128 ≤ (128:ℕ); decide) hn' hn')

end
end AStiel

namespace APrime
open AFinite Finset

theorem splitE (k : ℕ) (hk : 2 ≤ k) :
    E k = (∑ n ∈ range 128, (Real.log n)^2/(n:ℝ)^k) +
        ∑' n : ℕ, (Real.log ((n:ℝ)+128))^2/((n:ℝ)+128)^k := by
  simpa only [E,Nat.cast_add,Nat.cast_ofNat] using
    ((summable_E k hk).sum_add_tsum_nat_add 128).symm

lemma fourZ : 1.082323233 ≤ Z 4 ∧ Z 4 ≤ 1.082323234 := by
  rw [splitZ 4 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr finiteZ4.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr finiteZ4.2
  norm_num at h j
  constructor <;> linarith only [h,j,ATail.z4.1,ATail.z4.2]

lemma fiveZ : 1.036927755 ≤ Z 5 ∧ Z 5 ≤ 1.036927756 := by
  rw [splitZ 5 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr finiteZ5.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr finiteZ5.2
  norm_num at h j
  constructor <;> linarith only [h,j,ATail.z5.1,ATail.z5.2]

lemma fourD : D 4 ≤ 0.068911266 := by
  rw [splitD 4 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr finiteD4
  norm_num at h
  linarith only [h, (log_compare 4).2, ATail.d4.2]

lemma fiveD : 0.028573780 ≤ D 5 := by
  rw [splitD 5 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr finiteD5
  norm_num at h
  linarith only [h, (log_compare 5).1, ATail.d5.1]

lemma twoE : E 2 ≤ 1.989280235 := by
  rw [splitE 2 le_rfl]
  have h := Rat.cast_le (K:=ℝ) |>.mpr finiteE2
  norm_num at h
  linarith only [h, (sq_compare 2).2, ATail.e2.2]

lemma threeE : E 3 ≤ 0.239746918 := by
  rw [splitE 3 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr finiteE3
  norm_num at h
  linarith only [h, (sq_compare 3).2, ATail.e3.2]

lemma fourE : 0.0650581613 ≤ E 4 := by
  rw [splitE 4 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr finiteE4
  norm_num at h
  linarith only [h, (sq_compare 4).1, ATail.e4.1]

lemma fiveE : E 5 ≤ 0.0237313448 := by
  rw [splitE 5 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr finiteE5
  norm_num at h
  linarith only [h, (sq_compare 5).2, ATail.e5.2]

theorem twoG : G 2 ≤ 0.8844818365 := by
  have hp : 0 < Z 2 := by linarith [twoZ.1]
  apply le_of_mul_le_mul_left _ hp
  have h := mul_le_mul twoD.1 twoF.1 (by norm_num) (by linarith [twoD.1])
  linarith only [second_identity 2 le_rfl, h, twoE, twoZ.1]

theorem threeG : G 3 ≤ 0.1722807129 := by
  have hp : 0 < Z 3 := by linarith [threeZ.1]
  apply le_of_mul_le_mul_left _ hp
  have h := mul_le_mul threeD.1 threeF.1 (by norm_num) (by linarith [threeD.1])
  linarith only [second_identity 3 (by decide), h, threeE, threeZ.1]

theorem fourG : 0.0560558945 ≤ G 4 := by
  have hp : 0 < Z 4 := by linarith [fourZ.1]
  have hf : F 4 ≤ 0.063669766 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [identity 4 (by decide),fourZ.1,fourD]
  have hd : 0 ≤ D 4 := by
    apply tsum_nonneg
    intro n
    rcases eq_or_ne n 0 with rfl|h
    · simp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)) (by positivity)
  have h := mul_le_mul_of_nonneg_left hf hd
  apply le_of_mul_le_mul_left _ hp
  linarith only [second_identity 4 (by decide),h,fourD,fourE,fourZ.2]

theorem fiveG : G 5 ≤ 0.0221268649 := by
  have hp : 0 < Z 5 := by linarith [fiveZ.1]
  have hf : 0.027556191 ≤ F 5 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [identity 5 (by decide),fiveZ.2,fiveD]
  have h := mul_le_mul fiveD hf (by norm_num) (by linarith [fiveD])
  apply le_of_mul_le_mul_left _ hp
  linarith only [second_identity 5 (by decide), h, fiveE, fiveZ.1]

end APrime

noncomputable section
namespace APrime
open Finset

private def residual {K : Type} [Field K] (x : K) :=
  8 * (x^2 / (x^2-1)^2) + 6 * (x^3 / (x^3-1)^2) -
  8 * (x^4 / (x^4-1)^2) + 10 * (x^5 / (x^5-1)^2) -
  (8*x^2 - 10*x + 4) / (x^2 * (x-1)^2)

-- In the two positive odd powers, keeping only the first geometric
-- term leaves a numerator with nonnegative coefficients in x - 2.
private lemma residual_nonneg (x : ℝ) (hx : 2 ≤ x) : 0 ≤ residual x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x^2 - 1 := sub_pos.mpr (one_lt_pow₀ hx1 (by decide))
  have h4 : 0 < x^4 - 1 := sub_pos.mpr (one_lt_pow₀ hx1 (by decide))
  have hg (k : ℕ) (hk : k ≠ 0) : 1 / x^k ≤ x^k / (x^k - 1)^2 := by
    have h : 0 < x^k - 1 := sub_pos.mpr (one_lt_pow₀ hx1 hk)
    field_simp
    nlinarith
  have he :
      8 * (x^2 / (x^2-1)^2) + 6 * (1 / x^3) -
      8 * (x^4 / (x^4-1)^2) + 10 * (1 / x^5) -
      (8*x^2 - 10*x + 4) / (x^2 * (x-1)^2) =
      (12*(x-2)^7 + 154*(x-2)^6 + 840*(x-2)^5 + 2502*(x-2)^4 +
        4332*(x-2)^3 + 4254*(x-2)^2 + 2088*(x-2) + 354) /
        (x^5 * (x^4-1)^2) := by
    field_simp
    ring
  have hn : 0 ≤ x-2 := sub_nonneg.mpr hx
  have hp := le_trans (by positivity) he.ge
  unfold residual
  linarith only [hp, hg 3 (by decide), hg 5 (by decide)]

private def a2term (p : ℕ) : ℝ := if p.Prime then
  (8 * (p : ℝ)^2 - 10 * p + 4) / ((p:ℝ)^2 * ((p:ℝ) - 1)^2) * Real.log p ^ 2 else 0

private def gterm (k p : ℕ) : ℝ := if p.Prime then
  (Real.log p)^2 * (p:ℝ)^k / ((p:ℝ)^k-1)^2 else 0

private def majorant (p : ℕ) :=
  8 * gterm 2 p + 6 * gterm 3 p - 8 * gterm 4 p + 10 * gterm 5 p

private lemma majorant_sum :
    HasSum majorant (8*G 2 + 6*G 3 - 8*G 4 + 10*G 5) := by
  have h (k : ℕ) (hk : 2 ≤ k) : HasSum (gterm k) (G k) := (summable_G k hk).hasSum
  exact ((((h 2 (by decide)).mul_left 8).add ((h 3 (by decide)).mul_left 6)).sub
    ((h 4 (by decide)).mul_left 8)).add ((h 5 (by decide)).mul_left 10)

private lemma remainder_eq (p : ℕ) : majorant p - a2term p =
    if p.Prime then (Real.log p)^2 * residual (p : ℝ) else 0 := by
  unfold majorant gterm a2term residual
  split_ifs <;> ring

private lemma majorant_ge (p : ℕ) : 0 ≤ majorant p - a2term p := by
  rw [remainder_eq]
  split_ifs with hp
  · exact mul_nonneg (sq_nonneg _) (residual_nonneg _ (by exact_mod_cast hp.two_le))
  · exact le_rfl

private def lowerQ (p : ℕ) : ℚ := if p.Prime then
  (max 0 (AFinite.lo p))^2 * residual (p : ℚ) else 0

private lemma lower_le (p : ℕ) : (lowerQ p : ℝ) ≤ majorant p - a2term p := by
  rw [remainder_eq, lowerQ]
  split_ifs with hp
  · have hR : (residual (K := ℚ) p : ℝ) = residual (p : ℝ) := by
      unfold residual
      push_cast
      rfl
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_max, Rat.cast_zero, hR]
    have hu := max_le (Real.log_natCast_nonneg p) (AFinite.log_bounds p).1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) hu 2)
      (residual_nonneg _ (by exact_mod_cast hp.two_le))
  · simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma lower_cert : (0.18084624439 : ℚ) ≤ AFinite.sumQ lowerQ 128 := by
  decide +kernel

theorem A2_le : LL_S106SplitDecomp93.A2 ≤ 8*G 2 + 6*G 3 - 8*G 4 + 10*G 5 - 0.18084624439 := by
  have h0 (p : ℕ) : 0 ≤ a2term p := by
    unfold a2term
    split_ifs with hp
    · have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hu : 0 ≤ 8 * (p:ℝ)^2 - 10 * p + 4 := by nlinarith
      exact mul_nonneg (div_nonneg hu (by positivity)) (sq_nonneg _)
    · exact le_rfl
  have ha : Summable a2term := majorant_sum.summable.of_nonneg_of_le h0
    (fun p => sub_nonneg.mp (majorant_ge p))
  have hl : (0.18084624439:ℝ) ≤ AFinite.sumQ lowerQ 128 := by
    have h := Rat.cast_le (K:=ℝ) |>.mpr lower_cert
    norm_num at h ⊢
    exact h
  rw [AFinite.sum_cast] at hl
  have h := (hl.trans (sum_le_sum (fun p _ => lower_le p))).trans
    ((majorant_sum.summable.sub ha).sum_le_tsum (range 128) (fun p _ => majorant_ge p))
  rw [majorant_sum.summable.tsum_sub ha, majorant_sum.tsum_eq] at h
  exact le_sub_comm.mp h

end APrime
end

open LL_S106SplitDecomp93

theorem solution : -(9260623 / 1000000 : ℝ) ≤ A7 (3 / 2) := by
  have hA : A2 ≤ 7.701514219 := by
    linarith only [APrime.A2_le, APrime.twoG, APrime.threeG, APrime.fourG, APrime.fiveG]
  have hγ := AStiel.upper AFinite.highLog
  have hB : 4.23171677 ≤ A3 - Real.log 2 - Real.log 3 := by
    linarith only [APrime.A3_bounds.1, Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hπ : (3.1415926535:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
  -- Combine the linear and quadratic terms before substituting numerical bounds.
  have he : A7 (3/2) = 2/3 * Real.pi^2 + (A3 - Real.log 2 - Real.log 3)^2 -
      8 * Real.eulerMascheroniConstant^2 - 16 * stieltjes1 - 3 * Real.log 2 ^ 2 - 4*A2 := by
    unfold A7 A7one A4
    rw [Real.log_div (by norm_num) (by norm_num)]
    ring
  rw [he]
  have hg : 0 ≤ Real.eulerMascheroniConstant := by linarith [AGamma.bounds.1]
  linarith only [hA,hγ,pow_le_pow_left₀ (by norm_num) hB 2, pow_le_pow_left₀ (by norm_num) hπ 2,
    pow_le_pow_left₀ hg AGamma.bounds.2 2, pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) Real.log_two_lt_d9.le 2]
