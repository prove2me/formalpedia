-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_le_of_mem_uIcc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:39:02.837502+00:00
-- url     : https://prove2.me/submissions/003d8a5f-02a1-45fd-9060-fb35e653d1e6

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec

open MeasureTheory Filter Topology Set
open BOLDSelect.Balance
open scoped ENNReal

namespace BOLDSelect.Balance.Aux2

theorem X_rateE_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (h : rateI Fam x u θ ≠ ⊤) :
    rateE Fam x u θ = ENNReal.ofReal (rateI Fam x u θ).toReal := by
  unfold rateE EReal.toENNReal
  rw [if_neg h]

end BOLDSelect.Balance.Aux2

open BOLDSelect.Balance BOLDSelect.Balance.Aux2

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M)
    (hPx : IsProbabilityMeasure (Fam x (θ x))) (hix : Integrable id (Fam x (θ x)))
    (hmx : ∫ t, t ∂(Fam x (θ x)) = θ x)
    (hPy : IsProbabilityMeasure (Fam y (θ y))) (hiy : Integrable id (Fam y (θ y)))
    (hmy : ∫ t, t ∂(Fam y (θ y)) = θ y)
    (hdx : ∀ u ∈ uIcc (θ x) (θ y), (u, θ x) ∈ effDom Fam x)
    (hdy : ∀ u ∈ uIcc (θ x) (θ y), (u, θ y) ∈ effDom Fam y)
    (v : ℝ) (hv : v ∈ uIcc (θ x) (θ y)) :
    gammaRate Fam N θ x y ≤
      (N x : ℝ≥0∞) * rateE Fam x v (θ x) + (N y : ℝ≥0∞) * rateE Fam y v (θ y) := by
  obtain ⟨hu, heq⟩ := root_spec Fam N θ x y hPx hix hmx hPy hiy hmy hdx hdy
  set u := root Fam N θ x y
  set g : ℝ → ℝ := fun w => (N x : ℝ) * (rateI Fam x w (θ x)).toReal +
    (N y : ℝ) * (rateI Fam y w (θ y)).toReal
  have hfx : ∀ w ∈ uIcc (θ x) (θ y), rateI Fam x w (θ x) ≠ ⊤ := fun w hw => interior_subset (hdx w hw)
  have hfy : ∀ w ∈ uIcc (θ x) (θ y), rateI Fam y w (θ y) ≠ ⊤ := fun w hw => interior_subset (hdy w hw)
  have hconv : ConvexOn ℝ (uIcc (θ x) (θ y)) g := by
    have c1 := rateI_toReal_convexOn Fam x (θ x) hPx _ (convex_uIcc _ _) hfx
    have c2 := rateI_toReal_convexOn Fam y (θ y) hPy _ (convex_uIcc _ _) hfy
    exact (c1.smul (Nat.cast_nonneg (N x))).add (c2.smul (Nat.cast_nonneg (N y)))
  have hd : HasDerivAt g 0 u := by
    have d1 := (rateI_differentiableAt_of_mem_effDom Fam x u (θ x) hPx (hdx u hu)).hasDerivAt
    have d2 := (rateI_differentiableAt_of_mem_effDom Fam y u (θ y) hPy (hdy u hu)).hasDerivAt
    have := (d1.const_mul (N x : ℝ)).add (d2.const_mul (N y : ℝ))
    rw [← heq]; exact this
  have hmin : g u ≤ g v := by
    rcases lt_trichotomy u v with h | h | h
    · have := hconv.le_slope_of_hasDerivAt hu hv h hd
      rw [slope_def_field] at this
      have : 0 ≤ g v - g u := by
        have hp : 0 < v - u := sub_pos.2 h
        exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hp))
      linarith
    · rw [h]
    · have := hconv.slope_le_of_hasDerivAt hv hu h hd
      rw [slope_def_field] at this
      have hp : 0 < u - v := sub_pos.2 h
      have : g u - g v ≤ 0 := by
        rwa [div_le_iff₀ hp, zero_mul] at this
      linarith
  -- convert to ENNReal
  have conv : ∀ w ∈ uIcc (θ x) (θ y), (N x : ℝ≥0∞) * rateE Fam x w (θ x) +
      (N y : ℝ≥0∞) * rateE Fam y w (θ y) = ENNReal.ofReal (g w) := by
    intro w hw
    rw [X_rateE_eq Fam x w (θ x) hPx (hfx w hw), X_rateE_eq Fam y w (θ y) hPy (hfy w hw)]
    have h1 := EReal.toReal_nonneg (rateI_nonneg Fam x w (θ x) hPx)
    have h2 := EReal.toReal_nonneg (rateI_nonneg Fam y w (θ y) hPy)
    simp only [g]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  unfold gammaRate
  rw [conv u hu, conv v hv]
  exact ENNReal.ofReal_le_ofReal hmin

