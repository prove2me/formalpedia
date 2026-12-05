-- Prove2me | solution 1 for PowerSeries.noetherian_normal_domain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:08.071581+00:00
-- url     : https://prove2.me/submissions/13225698-405e-47e4-85fa-24112be7910a

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `PowerSeries.noetherian_normal_domain`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open scoped PowerSeries LaurentSeries nonZeroDivisors BigOperators

noncomputable section

namespace WeilConjectures.CommutativeAlgebra

private def seriesFieldEmbedding (R : Type u) [ringR : CommRing R] [_domainR : IsDomain R] :
    PowerSeries R →+* LaurentSeries (FractionRing R) :=
  (HahnSeries.ofPowerSeries ℤ (FractionRing R)).comp
    (PowerSeries.map (algebraMap R (FractionRing R)))

private theorem seriesFieldEmbedding_injective
    (R : Type u) [ringR : CommRing R] [_domainR : IsDomain R] :
    Function.Injective (seriesFieldEmbedding R) :=
  (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := FractionRing R)).comp
    (PowerSeries.map_injective _ (IsFractionRing.injective R (FractionRing R)))

private def fractionSeriesEmbedding
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R] :
    FractionRing (PowerSeries R) →+* LaurentSeries (FractionRing R) :=
  IsFractionRing.lift (seriesFieldEmbedding_injective R)

private theorem fractionSeriesEmbedding_algebraMap
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R] (p : PowerSeries R) :
    fractionSeriesEmbedding R (algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) p) =
      seriesFieldEmbedding R p :=
  IsFractionRing.lift_algebraMap (seriesFieldEmbedding_injective R) p

private theorem seriesFieldEmbedding_coeff
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R]
    (p : PowerSeries R) (z : ℤ) :
    (seriesFieldEmbedding R p).coeff z =
      if z < 0 then 0 else
        algebraMap R (FractionRing R) (PowerSeries.coeff z.natAbs p) := by
  change (((PowerSeries.map (algebraMap R (FractionRing R)) p :
      PowerSeries (FractionRing R)) : LaurentSeries (FractionRing R))).coeff z = _
  rw [PowerSeries.coeff_coe]
  split_ifs <;> simp only [PowerSeries.coeff_map]

private theorem seriesFieldEmbedding_coeff_nat
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R]
    (p : PowerSeries R) (n : ℕ) :
    (seriesFieldEmbedding R p).coeff (n : ℤ) =
      algebraMap R (FractionRing R) (PowerSeries.coeff n p) := by
  rw [seriesFieldEmbedding_coeff, if_neg (by omega)]
  rfl

private theorem seriesFieldEmbedding_order_nonneg
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R] (p : PowerSeries R) :
    0 ≤ (seriesFieldEmbedding R p).order := by
  by_contra! hn
  have hc : (seriesFieldEmbedding R p).coeff (seriesFieldEmbedding R p).order = 0 := by
    rw [seriesFieldEmbedding_coeff, if_pos hn]
  have hz : seriesFieldEmbedding R p = 0 := HahnSeries.coeff_order_eq_zero.mp hc
  rw [hz, HahnSeries.order_zero] at hn
  omega

private theorem seriesFieldEmbedding_leadingCoeff
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R] (p : PowerSeries R) :
    ∃ b : R, algebraMap R (FractionRing R) b = (seriesFieldEmbedding R p).leadingCoeff := by
  refine ⟨PowerSeries.coeff (seriesFieldEmbedding R p).order.natAbs p, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, seriesFieldEmbedding_coeff,
    if_neg (not_lt_of_ge (seriesFieldEmbedding_order_nonneg R p))]

private theorem laurent_leadingCoeff_pow
    {K : Type*} [fieldK : Field K] (w : LaurentSeries K) (e : ℕ) :
    (w ^ e).leadingCoeff = w.leadingCoeff ^ e := by
  induction e with
  | zero => simp only [pow_zero, HahnSeries.leadingCoeff_one]
  | succ e ih =>
    simp only [pow_succ, HahnSeries.leadingCoeff_mul, ih]

private theorem integral_fraction_uniform_denominator
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R]
    (q : FractionRing (PowerSeries R)) (hq : IsIntegral (PowerSeries R) q) :
    ∃ h : PowerSeries R, h ≠ 0 ∧ ∀ e : ℕ, ∃ p : PowerSeries R,
      seriesFieldEmbedding R p =
        seriesFieldEmbedding R h * (fractionSeriesEmbedding R q) ^ e := by
  obtain ⟨h, hh, hpowers⟩ := hq.isAlmostIntegral
  refine ⟨h, by simpa only [mem_nonZeroDivisors_iff_ne_zero] using hh, ?_⟩
  intro e
  obtain ⟨p, hp⟩ := hpowers e
  refine ⟨p, ?_⟩
  have he := congrArg (fractionSeriesEmbedding R) hp
  simpa only [Algebra.smul_def, map_mul, map_pow,
    fractionSeriesEmbedding_algebraMap] using he

private theorem integral_fraction_order_nonneg
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R]
    (q : FractionRing (PowerSeries R)) (hq : IsIntegral (PowerSeries R) q) :
    0 ≤ (fractionSeriesEmbedding R q).order := by
  by_cases hw : fractionSeriesEmbedding R q = 0
  · simp only [hw, HahnSeries.order_zero, le_refl]
  obtain ⟨h, hh, hpowers⟩ := integral_fraction_uniform_denominator R q hq
  have hh' : seriesFieldEmbedding R h ≠ 0 := by
    intro hz
    apply hh
    apply seriesFieldEmbedding_injective R
    simpa only [map_zero] using hz
  have hbound (e : ℕ) :
      0 ≤ (seriesFieldEmbedding R h).order +
        (e : ℤ) * (fractionSeriesEmbedding R q).order := by
    obtain ⟨p, hp⟩ := hpowers e
    have hn := seriesFieldEmbedding_order_nonneg R p
    rw [hp, HahnSeries.order_mul hh' (pow_ne_zero e hw),
      HahnSeries.order_pow, nsmul_eq_mul] at hn
    exact hn
  by_contra! hn
  have hn' : (fractionSeriesEmbedding R q).order ≤ -1 := by omega
  obtain ⟨e, he⟩ := exists_nat_gt (seriesFieldEmbedding R h).order
  have he0 : (0 : ℤ) ≤ (e : ℤ) := by omega
  have hm := mul_le_mul_of_nonneg_left hn' he0
  have hb := hbound e
  nlinarith

private theorem integral_fraction_leadingCoeff_almostIntegral
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R]
    (q : FractionRing (PowerSeries R)) (hq : IsIntegral (PowerSeries R) q) :
    IsAlmostIntegral R (fractionSeriesEmbedding R q).leadingCoeff := by
  obtain ⟨h, hh, hpowers⟩ := integral_fraction_uniform_denominator R q hq
  obtain ⟨b, hb⟩ := seriesFieldEmbedding_leadingCoeff R h
  have hb0 : b ≠ 0 := by
    intro hzero
    have hz : seriesFieldEmbedding R h = 0 :=
      HahnSeries.leadingCoeff_eq_zero.mp (by simpa only [hzero, map_zero] using hb.symm)
    apply hh
    apply seriesFieldEmbedding_injective R
    simpa only [map_zero] using hz
  refine ⟨b, by simpa only [mem_nonZeroDivisors_iff_ne_zero] using hb0, ?_⟩
  intro e
  obtain ⟨p, hp⟩ := hpowers e
  obtain ⟨c, hc⟩ := seriesFieldEmbedding_leadingCoeff R p
  refine ⟨c, ?_⟩
  change algebraMap R (FractionRing R) c =
    b • (fractionSeriesEmbedding R q).leadingCoeff ^ e
  rw [Algebra.smul_def, hc, hb]
  have hl := congrArg (fun w : LaurentSeries (FractionRing R) ↦ w.leadingCoeff) hp
  simpa only [HahnSeries.leadingCoeff_mul, laurent_leadingCoeff_pow] using hl

private theorem integral_fraction_leadingCoeff_mem
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R]
    [noetherianR : IsNoetherianRing R] [normalR : IsIntegrallyClosed R]
    (q : FractionRing (PowerSeries R)) (hq : IsIntegral (PowerSeries R) q) :
    ∃ a : R, algebraMap R (FractionRing R) a =
      (fractionSeriesEmbedding R q).leadingCoeff :=
  IsIntegrallyClosed.algebraMap_eq_of_integral
    (integral_fraction_leadingCoeff_almostIntegral R q hq).isIntegral

private theorem integral_fraction_coeff_of_lower_zero
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R]
    [noetherianR : IsNoetherianRing R] [normalR : IsIntegrallyClosed R]
    (q : FractionRing (PowerSeries R)) (hq : IsIntegral (PowerSeries R) q)
    (n : ℕ) (hlower : ∀ k < n, (fractionSeriesEmbedding R q).coeff (k : ℤ) = 0) :
    ∃ a : R, algebraMap R (FractionRing R) a =
      (fractionSeriesEmbedding R q).coeff (n : ℤ) := by
  by_cases hn : (fractionSeriesEmbedding R q).coeff (n : ℤ) = 0
  · exact ⟨0, by simp only [map_zero, hn]⟩
  have hw : fractionSeriesEmbedding R q ≠ 0 := by
    intro hz
    exact hn (by simp only [hz, HahnSeries.coeff_zero])
  have h0 := integral_fraction_order_nonneg R q hq
  have hle := HahnSeries.order_le_of_coeff_ne_zero hn
  have hge : (n : ℤ) ≤ (fractionSeriesEmbedding R q).order := by
    apply (HahnSeries.le_order_iff_forall hw).mpr
    intro z hz
    by_cases hz0 : z < 0
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hz0 h0)
    · cases z with
      | ofNat k =>
        have hk : ((k : ℕ) : ℤ) < (n : ℤ) := hz
        exact hlower k (by omega)
      | negSucc k => exact (hz0 (Int.negSucc_lt_zero k)).elim
  have ho : (fractionSeriesEmbedding R q).order = (n : ℤ) := le_antisymm hle hge
  obtain ⟨a, ha⟩ := integral_fraction_leadingCoeff_mem R q hq
  exact ⟨a, by simpa only [HahnSeries.leadingCoeff_eq, ho] using ha⟩

private theorem integral_fraction_coefficients_mem
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R]
    [noetherianR : IsNoetherianRing R] [normalR : IsIntegrallyClosed R]
    (q : FractionRing (PowerSeries R)) (hq : IsIntegral (PowerSeries R) q) :
    ∀ n : ℕ, ∃ a : R, algebraMap R (FractionRing R) a =
      (fractionSeriesEmbedding R q).coeff (n : ℤ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    let a : Fin n → R := fun i ↦ Classical.choose (IH i.val i.isLt)
    have ha (i : Fin n) : algebraMap R (FractionRing R) (a i) =
        (fractionSeriesEmbedding R q).coeff (i.val : ℤ) :=
      Classical.choose_spec (IH i.val i.isLt)
    let p : PowerSeries R := ∑ i : Fin n, PowerSeries.monomial i.val (a i)
    have hp (k : ℕ) (hk : k < n) : PowerSeries.coeff k p = a ⟨k, hk⟩ := by
      simp only [p, map_sum, PowerSeries.coeff_monomial]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j hj hne
        apply if_neg
        intro he
        exact hne (Fin.ext he.symm)
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    have hpn : PowerSeries.coeff n p = 0 := by
      simp only [p, map_sum, PowerSeries.coeff_monomial]
      apply Finset.sum_eq_zero
      intro i hi
      apply if_neg
      have := i.isLt
      omega
    let q' := q - algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) p
    have hq' : IsIntegral (PowerSeries R) q' := hq.sub isIntegral_algebraMap
    have hemb : fractionSeriesEmbedding R q' =
        fractionSeriesEmbedding R q - seriesFieldEmbedding R p := by
      simp only [q', map_sub, fractionSeriesEmbedding_algebraMap]
    have hlower (k : ℕ) (hk : k < n) :
        (fractionSeriesEmbedding R q').coeff (k : ℤ) = 0 := by
      rw [hemb, HahnSeries.coeff_sub, seriesFieldEmbedding_coeff_nat,
        hp k hk, ha ⟨k, hk⟩, sub_self]
    obtain ⟨c, hc⟩ := integral_fraction_coeff_of_lower_zero R q' hq' n hlower
    refine ⟨c, ?_⟩
    simpa only [hemb, HahnSeries.coeff_sub, seriesFieldEmbedding_coeff_nat,
      hpn, map_zero, sub_zero] using hc

private theorem integral_fraction_mem_powerSeries
    (R : Type u) [ringR : CommRing R] [domainR : IsDomain R]
    [noetherianR : IsNoetherianRing R] [normalR : IsIntegrallyClosed R]
    (q : FractionRing (PowerSeries R)) (hq : IsIntegral (PowerSeries R) q) :
    ∃ p : PowerSeries R,
      algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) p = q := by
  classical
  have hcoeff := integral_fraction_coefficients_mem R q hq
  let p : PowerSeries R := PowerSeries.mk (fun n ↦ Classical.choose (hcoeff n))
  have hemb : seriesFieldEmbedding R p = fractionSeriesEmbedding R q := by
    ext z
    cases z with
    | ofNat n =>
      change (seriesFieldEmbedding R p).coeff (n : ℤ) = (fractionSeriesEmbedding R q).coeff (n : ℤ)
      rw [seriesFieldEmbedding_coeff_nat, PowerSeries.coeff_mk]
      exact Classical.choose_spec (hcoeff n)
    | negSucc n =>
      have hz : (Int.negSucc n : ℤ) < (fractionSeriesEmbedding R q).order :=
        lt_of_lt_of_le (Int.negSucc_lt_zero n) (integral_fraction_order_nonneg R q hq)
      rw [seriesFieldEmbedding_coeff, if_pos (Int.negSucc_lt_zero n),
        HahnSeries.coeff_eq_zero_of_lt_order hz]
  refine ⟨p, ?_⟩
  apply (fractionSeriesEmbedding R).injective
  rw [fractionSeriesEmbedding_algebraMap, hemb]

private theorem integrallyClosedPowerSeries
    (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] :
    IsIntegrallyClosed (PowerSeries R) := by
  apply (isIntegrallyClosed_iff (FractionRing (PowerSeries R))).mpr
  intro q hq
  exact integral_fraction_mem_powerSeries R q hq

end WeilConjectures.CommutativeAlgebra

/-- $R[[t]]$ is a noetherian normal domain -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] :
    IsDomain (PowerSeries R) ∧ IsNoetherianRing (PowerSeries R) ∧
      IsIntegrallyClosed (PowerSeries R) := by
  exact ⟨inferInstance, inferInstance,
    WeilConjectures.CommutativeAlgebra.integrallyClosedPowerSeries R⟩
end

end
