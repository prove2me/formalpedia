-- Prove2me | solution 1 for FiniteEnergyPlane.T_eq_of_isNondegenerateEnd
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T12:46:14.342277+00:00
-- url     : https://prove2.me/submissions/72a20337-0890-4a2e-a781-b217244ffddf

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem T_eq_of_isNondegenerateEnd_aux {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (e : ℝ → ℝ → ℂ)
    (P Q : ReebOrbit H) (ε : ℝ) (hε : ε ≠ 0) (hP : IsNondegenerateEnd H u e P ε)
    (hQ : IsNondegenerateEnd H u e Q ε) : P.T = Q.T := by
  obtain ⟨d, -, -, -, ha, -⟩ := hP
  obtain ⟨d', -, -, -, ha', -⟩ := hQ
  obtain ⟨s₁, hs₁⟩ := ha 1 one_pos
  obtain ⟨s₂, hs₂⟩ := ha' 1 one_pos
  by_contra hne
  set k : ℝ := ε * (Q.T - P.T) with hk
  have hk0 : k ≠ 0 := mul_ne_zero hε (sub_ne_zero.2 (Ne.symm hne))
  have hkpos : 0 < |k| := abs_pos.2 hk0
  set D : ℝ := d' - d with hD
  set s : ℝ := max (max s₁ s₂) 0 + (3 + |D|) / |k| with hs
  have hs0 : 0 ≤ max (max s₁ s₂) 0 := le_max_right _ _
  have hq : 0 ≤ (3 + |D|) / |k| := div_nonneg (by positivity) hkpos.le
  have hss₁ : s₁ ≤ s := by
    have := le_trans (le_max_left s₁ s₂) (le_max_left (max s₁ s₂) 0); linarith
  have hss₂ : s₂ ≤ s := by
    have := le_trans (le_max_right s₁ s₂) (le_max_left (max s₁ s₂) 0); linarith
  have h1 := hs₁ s hss₁ 0
  have h2 := hs₂ s hss₂ 0
  rw [Real.norm_eq_abs] at h1 h2
  have hsum : |k * s + D| ≤ 2 := by
    have hkD : k * s + D = (endA H u e (s, 0) - ε * P.T * s - d) -
        (endA H u e (s, 0) - ε * Q.T * s - d') := by
      simp only [hk, hD]; ring
    rw [hkD]
    calc _ ≤ |endA H u e (s, 0) - ε * P.T * s - d| + |endA H u e (s, 0) - ε * Q.T * s - d'| :=
          abs_sub _ _
      _ ≤ 2 := by simp only at h1 h2; linarith
  have hks : 3 + |D| ≤ |k * s| := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s)]
    have : (3 + |D|) / |k| ≤ s := by linarith
    calc 3 + |D| = |k| * ((3 + |D|) / |k|) := by field_simp
      _ ≤ |k| * s := mul_le_mul_of_nonneg_left this hkpos.le
  have := abs_sub_abs_le_abs_sub (k * s) (-D)
  rw [sub_neg_eq_add, abs_neg] at this
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (e : ℝ → ℝ → ℂ)
    (P Q : ReebOrbit H) (ε : ℝ) (hε : ε ≠ 0) (hP : IsNondegenerateEnd H u e P ε)
    (hQ : IsNondegenerateEnd H u e Q ε) : P.T = Q.T :=
  T_eq_of_isNondegenerateEnd_aux H u e P Q ε hε hP hQ
