-- Prove2me | solution 1 for Young.Hybrid.zSeries_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:13:25.142576+00:00
-- url     : https://prove2.me/submissions/64f3fe2f-b58a-49d4-a365-6af6068bf806

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_f3.hex_85.Thm_Young_Hybrid_local_factor_eq
import Theorems.hex_6c.hex_c7.Thm_Young_Hybrid_norm_eFac_sub_one_le
import Theorems.hex_ce.hex_bb.Thm_Young_Hybrid_summable_norm_zTerm
import Theorems.hex_8e.hex_08.Thm_Young_Hybrid_tsum_zTerm_prime_pow
import Mathlib

/-!
# The Dirichlet series of Lemma 5.1 (blueprint, stage 4)

For `c, d ≥ 1` the blueprint's series is
`Z_{c,d}(s) = ∑_{m ∣ c^∞} ∑_{(n, cd) = 1} (n/φ(n)) (mn)^{-s}`.
Its coefficient at `n` depends only on the primes of `n`: a prime `p ∣ c` contributes `1`, a prime
`p ∣ d` with `p ∤ c` kills the term, and any other prime contributes `p/(p-1)`. So the coefficient
is `zCoef c d = ∏_{p ∣ n} g(p)`, a multiplicative function.

With `e_p(s) = 1 + p^{-s}/(p-1)` (this is the blueprint's `1 + p^{-1-s}/(1-p^{-1})`):

* `zSeries_hasSum`: for `Re s > 1`, `∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`, where
  `P(s) = ∏_p e_p(s)`, `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹` and
  `δ_d(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`.
* `differentiableOn_eProd`: `P` is holomorphic on `Re s > 0`, so `zCont c d = ζ P ν_c δ_d` is
  holomorphic on `Re s > 0` except at `s = 1` (`differentiableAt_zCont`).
* `tendsto_zCont_residue`: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)` as `s → 1`.
* `eProd_one`: `P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.
* Bounds on `Re s ≥ ε`: `norm_eProd_le` (`|P(s)| ≤ C_ε`), `norm_nuFac_le` (`|ν_c(s)| ≤ C_ε c^ε`)
  and `norm_deltaFac_le` (`|δ_d(s)| ≤ C_ε d^ε`).
-/

open Finset Complex Filter Topology

namespace Young.Hybrid

/-! ### `B^{ω(n)} ≪_ε n^ε` -/



/-! ### The local factor `e_p(s)` -/





















/-! ### The Euler product `P(s) = ∏_p e_p(s)` -/



theorem summable_primes_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable fun p : Nat.Primes ↦ 2 * ((p : ℕ) : ℝ) ^ (-1 - ε) :=
  (Nat.Primes.summable_rpow.2 (by linarith)).mul_left 2

theorem continuous_eFac_sub_one (p : Nat.Primes) :
    Continuous fun s : ℂ ↦ ((p : ℕ) : ℂ) ^ (-s) / (((p : ℕ) : ℂ) - 1) := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  exact (continuous_neg.const_cpow (Or.inl hp0)).div_const _

theorem hasProdLocallyUniformlyOn_eFac {ε : ℝ} (hε : 0 < ε) :
    HasProdLocallyUniformlyOn (fun (p : Nat.Primes) (s : ℂ) ↦ eFac p s) eProd
      {s : ℂ | ε < s.re} := by
  have hopen : IsOpen {s : ℂ | ε < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have := Summable.hasProdLocallyUniformlyOn_one_add (f := fun (p : Nat.Primes) (s : ℂ) ↦
      ((p : ℕ) : ℂ) ^ (-s) / (((p : ℕ) : ℂ) - 1)) hopen (summable_primes_rpow hε)
    (Eventually.of_forall fun p s hs ↦ by
      have := norm_eFac_sub_one_le p.2 (le_of_lt (show ε < s.re from hs))
      rwa [eFac, add_sub_cancel_left] at this)
    (fun p ↦ (continuous_eFac_sub_one p).continuousOn)
  exact this

theorem multipliable_eFac {s : ℂ} (hs : 0 < s.re) :
    Multipliable fun p : Nat.Primes ↦ eFac p s :=
  ((hasProdLocallyUniformlyOn_eFac (ε := s.re / 2) (by linarith)).hasProd
    (show s.re / 2 < s.re by linarith)).multipliable

theorem hasProd_eFac {s : ℂ} (hs : 0 < s.re) :
    HasProd (fun p : Nat.Primes ↦ eFac p s) (eProd s) :=
  (multipliable_eFac hs).hasProd







/-! ### The coefficients and the finite correction factors -/





















theorem zTerm_mul {c d : ℕ} (s : ℂ) {m n : ℕ} (h : Nat.Coprime m n) :
    zTerm c d s (m * n) = zTerm c d s m * zTerm c d s n := by
  have hm : zCoef c d (m * n) = zCoef c d m * zCoef c d n :=
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors (zLoc c d)).map_mul_of_coprime h
  rw [zTerm, zTerm, zTerm, hm, Nat.cast_mul, natCast_mul_natCast_cpow]
  ring











theorem hLoc_eq_one {c d p : ℕ} (hc : ¬ p ∣ c) (hd : ¬ p ∣ d) (s : ℂ) : hLoc c d p s = 1 := by
  simp [hLoc, hc, hd]

theorem prod_hLoc_eq {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) (s : ℂ) :
    ∏ p ∈ (c * d).primeFactors, hLoc c d p s = nuFac c s * deltaFac c d s := by
  have hU : (c * d).primeFactors = c.primeFactors ∪ d.primeFactors.filter (¬ · ∣ c) := by
    ext p
    simp only [Nat.primeFactors_mul hc hd, mem_union, mem_filter, Nat.mem_primeFactors]
    tauto
  have hD : Disjoint c.primeFactors (d.primeFactors.filter (¬ · ∣ c)) := by
    rw [disjoint_left]
    intro p hp hp'
    exact (mem_filter.1 hp').2 (Nat.dvd_of_mem_primeFactors hp)
  rw [hU, prod_union hD, nuFac, deltaFac]
  congr 1
  · exact prod_congr rfl fun p hp ↦ by simp [hLoc, Nat.dvd_of_mem_primeFactors hp]
  · refine prod_congr rfl fun p hp ↦ ?_
    rw [mem_filter] at hp
    simp [hLoc, hp.2, Nat.dvd_of_mem_primeFactors hp.1]

theorem hasProd_hLoc {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) (s : ℂ) :
    HasProd (fun p : Nat.Primes ↦ hLoc c d p s) (nuFac c s * deltaFac c d s) := by
  rw [← prod_hLoc_eq hc hd s]
  set S : Finset Nat.Primes := (c * d).primeFactors.subtype Nat.Prime
  have hS : ∏ p ∈ S, hLoc c d p s = ∏ p ∈ (c * d).primeFactors, hLoc c d p s := by
    have := Finset.prod_subtype_eq_prod_filter (s := (c * d).primeFactors)
      (fun n ↦ hLoc c d n s) (p := Nat.Prime)
    rw [filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp] at this
    exact this
  rw [← hS]
  refine hasProd_prod_of_ne_finset_one fun p hp ↦ hLoc_eq_one ?_ ?_ s
  · intro h
    exact hp (Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨p.2, dvd_mul_of_dvd_left h d,
      mul_ne_zero hc hd⟩))
  · intro h
    exact hp (Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨p.2, dvd_mul_of_dvd_right h c,
      mul_ne_zero hc hd⟩))



/-! ### Holomorphy and the residue at `s = 1` -/











/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

























end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid

/-- **Lemma 5.1, the Euler product**: for `Re s > 1`,
`∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`. -/
theorem solution {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    HasSum (zTerm c d s) (zCont c d s) := by
  have hs0 : 0 < s.re := by linarith
  have hE := EulerProduct.eulerProduct_hasProd (f := zTerm c d s) (by simp [zTerm, zCoef])
    (fun h ↦ zTerm_mul s h) (summable_norm_zTerm hs) (by simp [zTerm])
  have hR : HasProd (fun p : Nat.Primes ↦ ∑' e, zTerm c d s ((p : ℕ) ^ e)) (zCont c d s) := by
    have h3 := ((riemannZeta_eulerProduct_hasProd hs).mul (hasProd_eFac hs0)).mul
      (hasProd_hLoc hc hd s)
    rw [zCont, mul_assoc _ (nuFac c s)]
    convert h3 using 1
    ext p
    rw [tsum_zTerm_prime_pow p.2 hs, local_factor_eq p.2 hs0]
  rw [← hE.unique hR]
  exact (summable_norm_zTerm hs).of_norm.hasSum
