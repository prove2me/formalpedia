-- Prove2me | solution 1 for WeilConjectures.Etale.exists_away_lifts_prescribed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:05.528469+00:00
-- url     : https://prove2.me/submissions/832ba046-e99d-479f-9329-2de2039c3221

import Mathlib
import Definitions.hex_81.hex_c5.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterCommonOpen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_away_lifts_prescribed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open WeilConjectures.PoincareDuality.TraceFK (chartAwayToStalk)

namespace WeilConjectures.Etale

/-- Simultaneous lifting of finitely many germs to a basic open, with prescribed lifts -/
theorem _root_.solution {R : Type} [CommRing R] (p : PrimeSpectrum R) {ι : Type} [Finite ι]
    (u : ι → Localization.AtPrime p.asIdeal) (P : ι → Prop) (a : ι → R)
    (ha : ∀ i, P i → algebraMap R (Localization.AtPrime p.asIdeal) (a i) = u i) :
    ∃ (s : R) (hs : s ∉ p.asIdeal) (v : ι → Localization.Away s),
      (∀ i, chartAwayToStalk p s hs (v i) = u i) ∧ (∀ i j, u i = u j → v i = v j) ∧
      ∀ i, P i → v i = algebraMap R (Localization.Away s) (a i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let L := Localization.AtPrime p.asIdeal

  have hlift : ∀ g : L, ∃ (x : R) (y : p.asIdeal.primeCompl),
      IsLocalization.mk' L x y = g ∧ ((∃ i, P i ∧ u i = g) → ∃ i, P i ∧ u i = g ∧ x = a i ∧ (y : R) = 1) := by
    intro g
    by_cases h : ∃ i, P i ∧ u i = g
    · obtain ⟨i, hi, hg⟩ := h
      refine ⟨a i, 1, ?_, fun _ => ⟨i, hi, hg, rfl, rfl⟩⟩
      rw [IsLocalization.mk'_one, ha i hi, hg]
    · obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj p.asIdeal.primeCompl g
      refine ⟨x, y, ?_, fun h' => absurd h' h⟩
      rw [IsLocalization.mk'_eq_iff_eq_mul]; exact hxy.symm
  choose num den hnd hpre using hlift

  have hconf : ∀ i, ∃ c : p.asIdeal.primeCompl, P i → (c : R) * (a i - num (u i)) = 0 := by
    intro i
    by_cases hi : P i
    · obtain ⟨i₀, hi₀, hg, hx, -⟩ := hpre (u i) ⟨i, hi, rfl⟩
      have e : algebraMap R L (a i) = algebraMap R L (num (u i)) := by
        rw [ha i hi, hx, ha i₀ hi₀, hg]
      obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := p.asIdeal.primeCompl) e
      exact ⟨c, fun _ => by rw [mul_sub, hc, sub_self]⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose c hc using hconf
  let s : R := (∏ i, (den (u i) : R)) * ∏ i, (c i : R)
  have hs : s ∉ p.asIdeal := by
    have h1 : (∏ i, (den (u i) : R)) ∈ p.asIdeal.primeCompl :=
      prod_mem fun i _ => (den (u i)).2
    have h2 : (∏ i, (c i : R)) ∈ p.asIdeal.primeCompl := prod_mem fun i _ => (c i).2
    exact mul_mem h1 h2
  let S := Localization.Away s
  have hunit : ∀ r : R, r ∣ s → IsUnit (algebraMap R S r) := fun r hr =>
    isUnit_of_dvd_unit (map_dvd (algebraMap R S) hr) (IsLocalization.Away.algebraMap_isUnit s)
  have hden : ∀ i, IsUnit (algebraMap R S (den (u i))) := fun i =>
    hunit _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
  have hc' : ∀ i, IsUnit (algebraMap R S (c i)) := fun i =>
    hunit _ (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
  let F : L → S := fun g => algebraMap R S (num g) * Ring.inverse (algebraMap R S (den g))
  have hφ : ∀ r : R, chartAwayToStalk p s hs (algebraMap R S r) = algebraMap R L r := fun r =>
    IsLocalization.lift_eq _ r
  refine ⟨s, hs, fun i => F (u i), fun i => ?_, fun i j hij => by simp only [hij], fun i hi => ?_⟩
  ·
    rw [← hnd (u i), eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
    simp only [F, map_mul, hφ]
    rw [mul_assoc, ← hφ (den (u i)), ← map_mul, Ring.inverse_mul_cancel _ (hden i), map_one, mul_one]
  ·
    obtain ⟨i₀, -, -, -, hy⟩ := hpre (u i) ⟨i, hi, rfl⟩
    have h0 : algebraMap R S (c i) * (algebraMap R S (a i) - algebraMap R S (num (u i))) = 0 := by
      rw [← map_sub, ← map_mul, hc i hi, map_zero]
    have h1 : algebraMap R S (a i) = algebraMap R S (num (u i)) :=
      sub_eq_zero.mp ((hc' i).mul_right_eq_zero.mp h0)
    simp only [F, hy, map_one, Ring.inverse_one, mul_one]
    exact h1.symm

end WeilConjectures.Etale
end

end
