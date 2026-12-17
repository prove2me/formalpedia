-- Prove2me | solution 1 for WitnessExpansion.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T11:50:15.021284+00:00
-- url     : https://prove2.me/submissions/2601e971-945d-417b-9e80-cb5c41f0d8a6

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

open FermiCap.Gaussian

theorem coeff_one_sub_X_pow' (t j : ℕ) :
    ((1 - Polynomial.X : Polynomial ℝ) ^ t).coeff j = (-1 : ℝ) ^ j * (t.choose j : ℝ) := by
  have : (1 - Polynomial.X : Polynomial ℝ) ^ t = ((1 + Polynomial.X : Polynomial ℝ) ^ t).comp (-Polynomial.X) := by
    simp [sub_eq_add_neg, add_comm]
  rw [this]
  have h2 : ((1 + Polynomial.X : Polynomial ℝ) ^ t) = ((Polynomial.X + 1 : Polynomial ℝ) ^ t) := by rw [add_comm]
  rw [h2]
  rw [show ((Polynomial.X + 1 : Polynomial ℝ) ^ t).comp (-Polynomial.X) = ((Polynomial.X + 1 : Polynomial ℝ) ^ t).comp (Polynomial.C (-1) * Polynomial.X) by simp]
  rw [Polynomial.comp_C_mul_X_coeff]
  rw [Polynomial.coeff_X_add_one_pow]
  simp [mul_comm]

theorem kraw_coeff (r ℓ n : ℕ) (hl : ℓ ≤ n) :
    (-1 : ℝ) ^ ℓ * (kraw r (2 * ℓ) n : ℝ) =
      (((-(1 - Polynomial.X) ^ 2 : Polynomial ℝ) ^ ℓ) * (((1 + Polynomial.X) ^ 2 : Polynomial ℝ) ^ (n - ℓ))).coeff r := by
  have e1 : ((-(1 - Polynomial.X) ^ 2 : Polynomial ℝ) ^ ℓ) * (((1 + Polynomial.X) ^ 2 : Polynomial ℝ) ^ (n - ℓ))
      = Polynomial.C ((-1 : ℝ) ^ ℓ) * ((1 - Polynomial.X : Polynomial ℝ) ^ (2 * ℓ) * (1 + Polynomial.X) ^ (2 * n - 2 * ℓ)) := by
    rw [neg_pow, show 2 * n - 2 * ℓ = 2 * (n - ℓ) by omega, pow_mul, pow_mul (1 + Polynomial.X : Polynomial ℝ)]
    simp only [Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
    ring
  rw [e1, Polynomial.coeff_C_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold kraw
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_one_sub_X_pow', Polynomial.coeff_one_add_X_pow]

theorem core_identity (n : ℕ) (b c : ℕ → ℝ)
    (hc : ∑ ℓ ∈ Finset.range (n + 1), Polynomial.C (b ℓ) * Polynomial.X ^ ℓ =
      ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j) :
    ∑ ℓ ∈ Finset.range (n + 1), Polynomial.C (b ℓ) *
        (((-(1 - Polynomial.X) ^ 2 : Polynomial ℝ) ^ ℓ) * (((1 + Polynomial.X) ^ 2 : Polynomial ℝ) ^ (n - ℓ))) =
      ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        ((4 * Polynomial.X) ^ (n - 4 * j) * (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j) := by
  set V : Polynomial ℝ := (1 + Polynomial.X) ^ 2 with hV
  set W : Polynomial ℝ := -(1 - Polynomial.X) ^ 2 with hW
  apply RatFunc.algebraMap_injective ℝ
  set φ := algebraMap (Polynomial ℝ) (RatFunc ℝ) with hφ
  have hV0 : φ V ≠ 0 := by
    rw [hφ]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℝ)).mpr (by
      rw [hV]; exact pow_ne_zero _ (by
        intro h
        have := congrArg (fun p => p.eval 0) h
        simp at this))
  set x : RatFunc ℝ := (φ V)⁻¹ with hx
  have hVx : φ V * x = 1 := mul_inv_cancel₀ hV0
  set w : RatFunc ℝ := φ W * x with hw
  let E : Polynomial ℝ →+* RatFunc ℝ := Polynomial.eval₂RingHom (algebraMap ℝ (RatFunc ℝ)) w
  have hEC : ∀ r : ℝ, E (Polynomial.C r) = algebraMap ℝ (RatFunc ℝ) r := fun r => by
    simp [E]
  have hEX : E Polynomial.X = w := by simp [E]
  have hφC : ∀ r : ℝ, φ (Polynomial.C r) = algebraMap ℝ (RatFunc ℝ) r := fun r => by
    simp [hφ, ← Polynomial.algebraMap_apply]
  have L : ∀ ℓ ∈ Finset.range (n + 1), φ (Polynomial.C (b ℓ) * (W ^ ℓ * V ^ (n - ℓ))) =
      φ V ^ n * E (Polynomial.C (b ℓ) * Polynomial.X ^ ℓ) := by
    intro ℓ hℓ
    have hl : ℓ ≤ n := by simpa [Nat.lt_succ_iff] using hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    simp only [map_mul, map_pow, hEC, hEX, hφC, hw]
    have h1 : φ V ^ ℓ * x ^ ℓ = 1 := by rw [← mul_pow, hVx, one_pow]
    have e : ℓ + m - ℓ = m := by omega
    rw [e]
    calc _ = algebraMap ℝ (RatFunc ℝ) (b ℓ) * φ W ^ ℓ * φ V ^ m := by ring
      _ = algebraMap ℝ (RatFunc ℝ) (b ℓ) * φ W ^ ℓ * φ V ^ m * (φ V ^ ℓ * x ^ ℓ) := by rw [h1, mul_one]
      _ = _ := by ring
  have R : ∀ j ∈ Finset.range (n / 4 + 1),
      φ (Polynomial.C (c j) * ((4 * Polynomial.X) ^ (n - 4 * j) * (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j)) =
      φ V ^ n * E (Polynomial.C (c j) * (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j) := by
    intro j hj
    have hj4 : 4 * j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hj4
    have e : n - 4 * j = a := by omega
    rw [e]
    have hn : n = 4 * j + a := ha
    have h1 : φ V ^ a * x ^ a = 1 := by rw [← mul_pow, hVx, one_pow]
    have h3 : φ V ^ (3 * j) * x ^ (3 * j) = 1 := by rw [← mul_pow, hVx, one_pow]
    have hv : φ V = (1 + φ Polynomial.X) ^ 2 := by simp [hV]
    have hWv : φ W = -(1 - φ Polynomial.X) ^ 2 := by simp [hW]
    have h4 : (1 + w) = 4 * φ Polynomial.X * x := by
      have : 1 + w = (φ V * x) + φ W * x := by rw [hVx, hw]
      rw [this, ← add_mul, hv, hWv]; ring
    have h5 : (1 - w) = 2 * (1 + φ Polynomial.X ^ 2) * x := by
      have : 1 - w = (φ V * x) - φ W * x := by rw [hVx, hw]
      rw [this, ← sub_mul, hv, hWv]; ring
    have hlhs : φ (Polynomial.C (c j) * ((4 * Polynomial.X) ^ a * (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j))
        = algebraMap ℝ (RatFunc ℝ) (c j) * ((4 * φ Polynomial.X) ^ a * (-4 * (1 - φ Polynomial.X ^ 4) ^ 2) ^ j) := by
      simp [hφC, map_ofNat]
    have hrhs : E (Polynomial.C (c j) * (1 + Polynomial.X) ^ a * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j)
        = algebraMap ℝ (RatFunc ℝ) (c j) * (1 + w) ^ a * (w * (1 - w) ^ 2) ^ j := by
      simp [hEC, hEX]
    rw [hlhs, hrhs, h4, h5, hn]
    have hvn : φ V ^ (4 * j + a) = φ V ^ a * φ V ^ (3 * j) * φ V ^ j := by ring
    rw [hvn]
    have h6 : φ V * φ W * (4 * (1 + φ Polynomial.X ^ 2) ^ 2) =
        -4 * (1 - φ Polynomial.X ^ 4) ^ 2 := by rw [hv, hWv]; ring
    have hq : w * (2 * (1 + φ Polynomial.X ^ 2) * x) ^ 2 = (φ W * (4 * (1 + φ Polynomial.X ^ 2) ^ 2)) * x ^ 3 := by
      rw [hw]; ring
    symm
    rw [hq, mul_pow]
    calc _ = (φ V ^ a * x ^ a) * (φ V ^ (3 * j) * x ^ (3 * j)) * algebraMap ℝ (RatFunc ℝ) (c j) *
          (4 * φ Polynomial.X) ^ a * (φ V * (φ W * (4 * (1 + φ Polynomial.X ^ 2) ^ 2))) ^ j := by
          simp only [mul_pow, ← pow_mul]
          ring
      _ = _ := by rw [h1, h3, ← mul_assoc, h6]; ring
  rw [map_sum, map_sum, Finset.sum_congr rfl L, Finset.sum_congr rfl R, ← Finset.mul_sum,
    ← Finset.mul_sum, ← map_sum, ← map_sum, hc]

theorem coeff_term (n p j : ℕ) (cj : ℝ) (hp : 1 ≤ p) (hpn : p ≤ n / 4) (hj : j ≤ n / 4) :
    (Polynomial.C cj * ((4 * Polynomial.X) ^ (n - 4 * j) *
      (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j)).coeff (n - 4 * p) =
    if p ≤ j then (-1 : ℝ) ^ p * ((4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * cj) else 0 := by
  have hj4 : 4 * j ≤ n := by omega
  have hp4 : 4 * p ≤ n := by omega
  have e : (Polynomial.C cj * ((4 * Polynomial.X) ^ (n - 4 * j) *
      (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j)) =
      Polynomial.C (cj * 4 ^ (n - 4 * j) * (-4) ^ j) *
        (Polynomial.X ^ (n - 4 * j) * Polynomial.expand ℝ 4 ((1 - Polynomial.X) ^ (2 * j))) := by
    simp only [map_pow, map_sub, map_one, Polynomial.expand_X, pow_mul, mul_pow, Polynomial.C_mul,
      Polynomial.C_pow]
    have h4 : (Polynomial.C (4 : ℝ)) = 4 := map_ofNat Polynomial.C 4
    have h4' : (Polynomial.C (-4 : ℝ)) = -4 := by rw [map_neg, map_ofNat]
    rw [h4, h4']
    ring
  rw [e, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_expand (by norm_num)]
  by_cases h : p ≤ j
  · have h1 : n - 4 * j ≤ n - 4 * p := by omega
    have h2 : n - 4 * p - (n - 4 * j) = 4 * (j - p) := by omega
    rw [if_pos h1, h2, if_pos (Dvd.intro _ rfl), if_pos h, Nat.mul_div_cancel_left _ (by norm_num),
      coeff_one_sub_X_pow']
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e3 : n - 3 * (p + m) = (n - 4 * (p + m)) + (p + m) := by omega
    rw [e3, pow_add]
    rw [show p + m - p = m by omega, pow_add, neg_pow, pow_add]
    have h44 : (-4 : ℝ) ^ m = (-1) ^ m * 4 ^ m := by rw [← mul_pow]; norm_num
    have hm : ((-1 : ℝ) ^ m) * ((-1) ^ m) = 1 := by rw [← mul_pow]; norm_num
    rw [h44]
    linear_combination (cj * 4 ^ (n - 4 * (p + m)) * ((-1) ^ p * 4 ^ p * 4 ^ m) *
      ((2 * (p + m)).choose m : ℝ)) * hm
  · have h1 : ¬ n - 4 * j ≤ n - 4 * p := by omega
    rw [if_neg h1, if_neg h]; simp

theorem main (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hψ : IsFixedParityPure n ψ) (c : ℕ → ℝ)
    (hc0 : c 0 = 1) (hc : genB n ψ = ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n / 4) :
    sFun n (n - 4 * p) ψ = (-1 : ℝ) ^ p * ∑ j ∈ Finset.Icc p (n / 4),
      (4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j := by
  have hc' : ∑ ℓ ∈ Finset.range (n + 1), Polynomial.C (sectorPurity n ℓ ψ) * Polynomial.X ^ ℓ =
      ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j := by
    unfold genB at hc; exact hc
  have hcore := core_identity n (fun ℓ => sectorPurity n ℓ ψ) c hc'
  have h1 : sFun n (n - 4 * p) ψ = (∑ ℓ ∈ Finset.range (n + 1), Polynomial.C (sectorPurity n ℓ ψ) *
        (((-(1 - Polynomial.X) ^ 2 : Polynomial ℝ) ^ ℓ) * (((1 + Polynomial.X) ^ 2 : Polynomial ℝ) ^ (n - ℓ)))).coeff (n - 4 * p) := by
    rw [Polynomial.finset_sum_coeff]
    unfold sFun
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hl : ℓ ≤ n := by simpa [Nat.lt_succ_iff] using hℓ
    rw [Polynomial.coeff_C_mul, ← kraw_coeff _ _ _ hl]
    ring
  rw [h1, hcore, Polynomial.finset_sum_coeff]
  have h2 : ∀ j ∈ Finset.range (n / 4 + 1), (Polynomial.C (c j) *
      ((4 * Polynomial.X) ^ (n - 4 * j) * (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j)).coeff (n - 4 * p) =
      if p ≤ j then (-1 : ℝ) ^ p * ((4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j) else 0 :=
    fun j hj => coeff_term n p j (c j) hp1 hpn (by simpa [Nat.lt_succ_iff] using hj)
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

end WitnessExpansion

theorem solution (n : ℕ) (hn : 4 ≤ n) (ψ : FermiCap.Gaussian.Op n) (hψ : WitnessExpansion.IsFixedParityPure n ψ) (c : ℕ → ℝ)
    (hc0 : c 0 = 1) (hc : WitnessExpansion.genB n ψ = ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n / 4) :
    WitnessExpansion.sFun n (n - 4 * p) ψ = (-1 : ℝ) ^ p * ∑ j ∈ Finset.Icc p (n / 4),
      (4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j :=
  WitnessExpansion.main n hn ψ hψ c hc0 hc p hp1 hpn
