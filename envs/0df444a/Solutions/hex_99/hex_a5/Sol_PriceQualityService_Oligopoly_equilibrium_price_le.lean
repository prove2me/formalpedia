-- Prove2me | solution 1 for PriceQualityService.Oligopoly.equilibrium_price_le
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T11:15:20.071232+00:00
-- url     : https://prove2.me/submissions/619707ab-1484-46d7-903a-76a0875a8b11

import Mathlib
import Definitions.hex_b8.hex_b7.Def_PriceQualityService_Oligopoly_PriceRoot
import Theorems.hex_f1.hex_ec.Thm_PriceQualityService_Oligopoly_priceRoot_spec

open PriceQualityService.Oligopoly in
theorem solution {N : ℕ} (α a b c s q t : Fin N → ℝ) (Ao m : ℝ) (hAo : 0 < Ao)
    (hA : IsAggregateRoot α a b c s q t Ao)
    (hm : m = 1 + ∑ i, Real.exp (α i * q i - c i * q i ^ 2 - t i * (a i - b i * q i - s i) - m))
    (i : Fin N) :
    priceRoot (unitCost a b c q t i) (baseUtility α s q t i) Ao ≤ m + unitCost a b c q t i := by
  set k := unitCost a b c q t
  set w := baseUtility α s q t
  have hexp : ∀ j, α j * q j - c j * q j ^ 2 - t j * (a j - b j * q j - s j) - m = w j - k j - m := by
    intro j; simp only [w, k, baseUtility, unitCost]; ring
  simp only [hexp] at hm
  set φ := priceRoot (k i) (w i) Ao with hφdef
  obtain ⟨⟨hk, -, heq⟩, -⟩ := (priceRoot_spec (k i) (w i)).1 Ao hAo
  rw [← hφdef] at hk heq
  have hsum : 1 + ∑ j, Real.exp (w j - priceRoot (k j) (w j) Ao) = Ao := by
    have h := hA
    unfold IsAggregateRoot at h
    rw [← Finset.sum_div, ← add_div, div_eq_one_iff_eq hAo.ne'] at h
    exact h
  have hei : Real.exp (w i - φ) ≤ ∑ j, Real.exp (w j - priceRoot (k j) (w j) Ao) :=
    Finset.single_le_sum (f := fun j => Real.exp (w j - priceRoot (k j) (w j) Ao))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hgap : 1 ≤ Ao - Real.exp (w i - φ) := by linarith
  have hmul : (φ - k i) * (Ao - Real.exp (w i - φ)) = Ao := by
    have h2 : (φ - k i) * (1 - Real.exp (w i - φ) / Ao) * Ao =
        (φ - k i) * (Ao - Real.exp (w i - φ)) := by field_simp
    rw [← h2, ← heq, one_mul]
  have hEi : Real.exp (w i - k i - m) ≤ ∑ j, Real.exp (w j - k j - m) :=
    Finset.single_le_sum (f := fun j => Real.exp (w j - k j - m))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  by_contra H
  push_neg at H
  have he : Real.exp (w i - φ) < Real.exp (w i - k i - m) := Real.exp_lt_exp.mpr (by linarith)
  have hm1 : 1 ≤ m := by
    have : 0 ≤ ∑ j, Real.exp (w j - k j - m) := Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
    linarith
  -- (φ - k - 1)(Ao - e) = e, so φ - k - 1 ≤ e
  have hkey : (φ - k i - 1) * (Ao - Real.exp (w i - φ)) = Real.exp (w i - φ) := by linarith
  have hle : φ - k i - 1 ≤ Real.exp (w i - φ) := by
    have hpos : 0 ≤ φ - k i - 1 := by linarith
    nlinarith
  linarith
