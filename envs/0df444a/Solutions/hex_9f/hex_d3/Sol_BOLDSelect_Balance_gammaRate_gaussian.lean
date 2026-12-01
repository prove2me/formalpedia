-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:05:39.354299+00:00
-- url     : https://prove2.me/submissions/7a04d24b-484d-4ee8-a5e4-28ee13d247f5

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma gau_spos {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (x : Fin M) : 0 < (s x : ℝ) :=
  lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))

lemma gau_toReal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    (rateI Fam x u θ).toReal = (u - θ) ^ 2 / (2 * (s x : ℝ)) := by
  rw [rateI_gaussian Fam s hs hFam, EReal.toReal_coe]

lemma gau_rateE {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateE Fam x u θ = ENNReal.ofReal ((u - θ) ^ 2 / (2 * (s x : ℝ))) := by
  unfold rateE
  rw [rateI_gaussian Fam s hs hFam, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe]

lemma gau_rateD {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateD Fam x u θ = (u - θ) / (s x : ℝ) := by
  have hv := gau_spos s hs x
  unfold rateD
  have hf : (fun v => (rateI Fam x v θ).toReal) = fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)) := by
    funext v; exact gau_toReal Fam s hs hFam x v θ
  rw [hf]
  have hd : HasDerivAt (fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)))
      ((2 : ℕ) * (u - θ) ^ (2 - 1) * 1 / (2 * (s x : ℝ))) u :=
    (((hasDerivAt_id u).sub_const θ).pow 2).div_const _
  rw [hd.deriv]
  field_simp
  push_cast
  ring

lemma gau_root {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y) :
    root Fam N θ x y = ((N x : ℝ) / s x * θ x + (N y : ℝ) / s y * θ y) /
      ((N x : ℝ) / s x + (N y : ℝ) / s y) := by
  have hvx := gau_spos s hs x
  have hvy := gau_spos s hs y
  have hNx : (0 : ℝ) < N x := by exact_mod_cast hx
  have hNy : (0 : ℝ) < N y := by exact_mod_cast hy
  set A : ℝ := (N x : ℝ) / s x with hA
  set B : ℝ := (N y : ℝ) / s y with hB
  have hApos : 0 < A := div_pos hNx hvx
  have hBpos : 0 < B := div_pos hNy hvy
  have key : ∀ c : ℝ, (N x : ℝ) * rateD Fam x c (θ x) + (N y : ℝ) * rateD Fam y c (θ y) = 0 ↔
      c = (A * θ x + B * θ y) / (A + B) := by
    intro c
    rw [gau_rateD Fam s hs hFam, gau_rateD Fam s hs hFam]
    have e : (N x : ℝ) * ((c - θ x) / s x) + (N y : ℝ) * ((c - θ y) / s y)
        = A * (c - θ x) + B * (c - θ y) := by rw [hA, hB]; ring
    rw [e, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have hmem : (A * θ x + B * θ y) / (A + B) ∈ Set.uIcc (θ x) (θ y) := by
    rcases le_total (θ x) (θ y) with h | h
    · rw [Set.uIcc_of_le h]
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [Set.uIcc_of_ge h]
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
  have hex : ∃ u ∈ Set.uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 :=
    ⟨_, hmem, (key _).2 rfl⟩
  unfold root
  rw [dif_pos hex]
  exact (key _).1 hex.choose_spec.2

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y) :
    gammaRate Fam N θ x y = ENNReal.ofReal ((θ x - θ y) ^ 2 /
      (2 * ((s x : ℝ) / N x + (s y : ℝ) / N y))) := by
  have hvx := gau_spos s hs x
  have hvy := gau_spos s hs y
  have hNx : (0 : ℝ) < N x := by exact_mod_cast hx
  have hNy : (0 : ℝ) < N y := by exact_mod_cast hy
  unfold gammaRate
  rw [gau_root Fam s hs hFam N θ x y hx hy, gau_rateE Fam s hs hFam, gau_rateE Fam s hs hFam]
  rw [← ENNReal.ofReal_natCast (N x), ← ENNReal.ofReal_natCast (N y),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

