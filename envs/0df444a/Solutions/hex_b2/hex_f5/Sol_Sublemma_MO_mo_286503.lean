-- Prove2me | solution 1 for Sublemma.MO.mo_286503
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:45.678972+00:00
-- url     : https://prove2.me/submissions/a8b8cf26-21fe-4df4-9970-c065f1c49c3a

import Mathlib

set_option autoImplicit false

open HahnSeries

theorem key (F : Type*) [Field F] (q : Polynomial F) (f : LaurentSeries F) (n : ℤ) :
    (((q : PowerSeries F) : LaurentSeries F) * f).coeff n
      = ∑ i ∈ q.support, q.coeff i * f.coeff (n - (i : ℤ)) := by
  conv_lhs => rw [q.as_sum_support]
  have h0 : ((∑ i ∈ q.support, Polynomial.monomial i (q.coeff i) : Polynomial F) : PowerSeries F)
      = ∑ i ∈ q.support, ((Polynomial.monomial i (q.coeff i) : Polynomial F) : PowerSeries F) :=
    map_sum (Polynomial.coeToPowerSeries.ringHom) _ _
  rw [h0, map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ((Polynomial.monomial i (q.coeff i) : Polynomial F) : PowerSeries F)
      = PowerSeries.C (q.coeff i) * PowerSeries.X ^ i := by
    rw [Polynomial.coe_monomial, ← PowerSeries.monomial_eq_C_mul_X_pow]
  have h2 : (HahnSeries.ofPowerSeries ℤ F)
      ((Polynomial.monomial i (q.coeff i) : Polynomial F) : PowerSeries F)
      = HahnSeries.single (i : ℤ) (q.coeff i) := by
    rw [h1, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow,
      HahnSeries.C_apply, HahnSeries.single_mul_single]
    simp
  rw [h2]
  have := HahnSeries.coeff_single_mul_add (r := q.coeff i) (x := f) (a := n - (i:ℤ)) (b := (i:ℤ))
  rwa [sub_add_cancel] at this

theorem solution : ∀ (F : Type*) [Field F] (f : LaurentSeries F),
    (∃ r : RatFunc F, (r : LaurentSeries F) = f) ↔
    ∃ q : Polynomial F, q ≠ 0 ∧ ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∑ i ∈ q.support, q.coeff i * f.coeff (n - (i : ℤ)) = 0 := by
  intro F _ f
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r.denom, r.denom_ne_zero, (r.num.natDegree : ℤ) + 1, fun n hn => ?_⟩
    rw [← key]
    have h : ((r.denom : PowerSeries F) : LaurentSeries F) * (r : LaurentSeries F)
        = ((r.num : PowerSeries F) : LaurentSeries F) := by
      rw [RatFunc.coe_coe, RatFunc.coe_coe, ← map_mul]
      congr 1
      have e := RatFunc.num_div_denom r
      have : (algebraMap (Polynomial F) (RatFunc F)) r.denom ≠ 0 := by
        simpa using r.denom_ne_zero
      have e2 : (algebraMap (Polynomial F) (RatFunc F)) r.denom * r
          = (algebraMap (Polynomial F) (RatFunc F)) r.num := by
        rw [mul_comm]; exact ((div_eq_iff this).mp e).symm
      exact e2
    rw [h]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (a := n) (by omega)
    rw [LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨q, hq, N, hN⟩
    set g : LaurentSeries F := ((q : PowerSeries F) : LaurentSeries F) * f with hg
    have hgc : ∀ n : ℤ, N ≤ n → g.coeff n = 0 := fun n hn => by rw [hg, key]; exact hN n hn
    have hgr : ∃ r : RatFunc F, (r : LaurentSeries F) = g := by
      set K : ℕ := (N - g.order).toNat with hK
      have hP : ((g.powerSeriesPart.trunc K : Polynomial F) : PowerSeries F)
          = g.powerSeriesPart := by
        ext n
        rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
        split_ifs with h
        · rfl
        · rw [LaurentSeries.powerSeriesPart_coeff]
          exact (hgc _ (by omega)).symm
      have hs : ∀ k : ℕ, ∃ r : RatFunc F,
          (r : LaurentSeries F) = HahnSeries.single (k : ℤ) (1 : F) := by
        intro k
        refine ⟨RatFunc.X ^ k, ?_⟩
        rw [map_pow, RatFunc.coe_X, HahnSeries.single_pow]
        simp
      have hs' : ∃ r : RatFunc F,
          (r : LaurentSeries F) = HahnSeries.single g.order (1 : F) := by
        rcases Int.eq_nat_or_neg g.order with ⟨k, hk | hk⟩
        · rw [hk]; exact hs k
        · obtain ⟨r, hr⟩ := hs k
          refine ⟨r⁻¹, ?_⟩
          rw [hk, map_inv₀, hr]
          refine inv_eq_of_mul_eq_one_right ?_
          rw [HahnSeries.single_mul_single]
          simp
      obtain ⟨r, hr⟩ := hs'
      refine ⟨r * (algebraMap (Polynomial F) (RatFunc F) (g.powerSeriesPart.trunc K)), ?_⟩
      have e := RatFunc.coe_coe (g.powerSeriesPart.trunc K)
      rw [hP] at e
      rw [map_mul, hr]
      refine Eq.trans ?_ g.single_order_mul_powerSeriesPart
      congr 1
      exact e.symm
    obtain ⟨r, hr⟩ := hgr
    refine ⟨r / (algebraMap (Polynomial F) (RatFunc F) q), ?_⟩
    have hq' : ((q : PowerSeries F) : LaurentSeries F) ≠ 0 := fun h =>
      hq (Polynomial.coe_injective F (HahnSeries.ofPowerSeries_injective (by rw [h, Polynomial.coe_zero, map_zero])))
    have h3 : ((algebraMap (Polynomial F) (RatFunc F) q : RatFunc F) : LaurentSeries F)
        = ((q : PowerSeries F) : LaurentSeries F) := (RatFunc.coe_coe q).symm
    rw [map_div₀, hr, h3, hg]
    exact mul_div_cancel_left₀ _ hq'
