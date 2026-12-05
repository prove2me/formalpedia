-- Prove2me | solution 1 for ReservationPolicy.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T11:26:59.517144+00:00
-- url     : https://prove2.me/submissions/04722c21-4ab9-405b-b450-8d80c740fc61

import Mathlib
import Definitions.hex_bd.hex_6f.Def_ReservationPolicy_Params_Valid
import Definitions.hex_83.hex_fd.Def_ReservationPolicy_IsInvestBenchmark
import Definitions.hex_d3.hex_d9.Def_ReservationPolicy_IsPolicyEq
import Definitions.hex_f8.hex_da.Def_ReservationPolicy_Feasible
import Definitions.hex_85.hex_8d.Def_ReservationPolicy_welfare
import Definitions.hex_2c.hex_b9.Def_ReservationPolicy_EI
import Definitions.hex_55.hex_7e.Def_ReservationPolicy_Params_kappaStar
import Definitions.hex_59.hex_e1.Def_ReservationPolicy_Params_sZero
import Definitions.hex_be.hex_f0.Def_ReservationPolicy_Params_dX
import Definitions.hex_59.hex_45.Def_ReservationPolicy_Params_dY
import Definitions.hex_25.hex_93.Def_ReservationPolicy_Params_sStar
import Theorems.hex_b4.hex_e7.Thm_ReservationPolicy_eq_4
import Theorems.hex_74.hex_fd.Thm_ReservationPolicy_eq_11
import Theorems.hex_d3.hex_a0.Thm_ReservationPolicy_eq_26_27
import Theorems.hex_de.hex_a8.Thm_ReservationPolicy_eq_28
import Theorems.hex_27.hex_67.Thm_ReservationPolicy_eq_32
import Theorems.hex_61.hex_52.Thm_ReservationPolicy_eq_47
import Theorems.hex_f9.hex_a6.Thm_ReservationPolicy_eq_51_52
import Theorems.hex_fd.hex_bd.Thm_ReservationPolicy_eq_56
import Theorems.hex_2c.hex_5e.Thm_ReservationPolicy_proposition_5

open MeasureTheory

namespace ReservationPolicy

lemma p6_noise_apply (S : Set ℝ) :
    noise S = 2⁻¹ * volume (S ∩ Set.Icc (-1 : ℝ) 1) := by
  simp [noise, Measure.restrict_apply' measurableSet_Icc]

lemma p6_abs_lt (m d : ℝ) (h0 : 0 < admitProb m d) (h1 : admitProb m d < 1) :
    |d - m| < 1 := by
  rw [abs_lt]
  unfold admitProb at h0 h1
  rw [measureReal_def, p6_noise_apply] at h0 h1
  constructor
  · by_contra hc
    rw [not_lt] at hc
    have hsub : Set.Ioc (-1 : ℝ) 1 ⊆ {ε | d < m + ε} ∩ Set.Icc (-1 : ℝ) 1 := by
      intro ε hε
      exact ⟨by simp only [Set.mem_ofPred_eq]; linarith [hε.1], hε.1.le, hε.2⟩
    have hsub2 : {ε | d < m + ε} ∩ Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.inter_subset_right
    have hv1 := measure_mono (μ := volume) hsub
    have hv2 := measure_mono (μ := volume) hsub2
    rw [Real.volume_Ioc] at hv1
    rw [Real.volume_Icc] at hv2
    norm_num at hv1 hv2
    have heq : volume ({ε | d < m + ε} ∩ Set.Icc (-1 : ℝ) 1) = 2 := le_antisymm hv2 hv1
    rw [heq] at h1
    norm_num at h1
  · by_contra hc
    rw [not_lt] at hc
    have hemp : {ε | d < m + ε} ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by
      ext ε
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h _ h2
      linarith
    rw [hemp] at h0
    simp at h0

lemma p6_admit (m d : ℝ) (h0 : 0 < admitProb m d) (h1 : admitProb m d < 1) :
    admitProb m d = (1 - d + m) / 2 :=
  eq_4 m d (p6_abs_lt m d h0 h1)

lemma p6_exists (P : Params) (hP : P.Valid) (hκ : P.κ ≤ P.kappaStar) :
    ∃ b, IsInvestBenchmark P b := by
  have h11 := eq_11 P hP
  obtain ⟨hr0, hr1, hr2, -⟩ := eq_28 P hP
  have h32 := eq_32 P hP
  obtain ⟨hk, hϕ0, hϕ1, hα0, hα1, -, -, hz⟩ := hP
  have hB : 0 < 8 * P.k - P.ϕ ^ 2 := by nlinarith
  have hC : 0 < 8 * P.k - 1 := by linarith
  have hD : 0 < (8 * P.k - P.ϕ ^ 2) * (8 * P.k - 1 - P.α) -
      P.ϕ ^ 2 * (1 - P.α) * (8 * P.k - 1) := by
    nlinarith [mul_pos (mul_pos hC (sub_pos.2 hα1)) (by nlinarith : (0:ℝ) < 8 * P.k - 2 * P.ϕ ^ 2),
      mul_pos hα0 (by linarith : (0:ℝ) < 8 * P.k - 2), hB]
  have hden : 0 < 32 * P.k ^ 2 + P.ϕ ^ 2 -
      4 * P.k * (1 + 2 * P.ϕ ^ 2 + P.α * (1 - P.ϕ ^ 2)) := by nlinarith
  set D := (8 * P.k - P.ϕ ^ 2) * (8 * P.k - 1 - P.α) -
      P.ϕ ^ 2 * (1 - P.α) * (8 * P.k - 1) with hDdef
  set ex := 2 * (1 - P.z) * (8 * P.k - P.ϕ ^ 2) / D with hex
  set ey := 2 * (1 - P.z) * (8 * P.k - 1) * P.ϕ / D with hey
  set d := P.dStar with hd
  have hDne : D ≠ 0 := hD.ne'
  have hX : (1 - d + ex) / 2 = P.rhoXStar := by
    have := hden.ne'
    rw [hd, hex, Params.dStar, Params.rhoXStar, ← hDdef]
    rw [div_eq_div_iff (by norm_num) this]
    field_simp
    ring
  have hY : (1 - d + P.ϕ * ey) / 2 = P.rhoYStar := by
    have := hden.ne'
    rw [hd, hey, Params.dStar, Params.rhoYStar, ← hDdef]
    rw [div_eq_div_iff (by norm_num) this]
    field_simp
    ring
  have hex1 : ex = (1 + d) / (8 * P.k - 1) := by
    rw [hd, hex, Params.dStar, ← hDdef]
    field_simp
    ring
  have hey1 : ey = (1 + d) * P.ϕ / (8 * P.k - P.ϕ ^ 2) := by
    rw [hd, hey, Params.dStar, ← hDdef]
    field_simp
    ring
  have hax : |d - ex| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hay : |d - P.ϕ * ey| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hpx : admitProb ex d = P.rhoXStar := by rw [eq_4 _ _ hax, hX]
  have hpy : admitProb (P.ϕ * ey) d = P.rhoYStar := by rw [eq_4 _ _ hay, hY]
  have hex0 : 0 ≤ ex := by rw [hex]; apply div_nonneg _ hD.le; nlinarith
  have hey0 : 0 ≤ ey := by
    rw [hey]
    exact div_nonneg (mul_pos (mul_pos (mul_pos two_pos (by linarith)) hC) hϕ0).le hD.le
  have hgx : InvestGroup P ex d ((1 + d + ex) / 2) :=
    ((h11 d).1 _ _).2 ⟨⟨hex0, by rw [hpx]; linarith, by rw [hpx]; exact hr2⟩, hex1, rfl⟩
  have hgy : PlainGroup P ey d ((1 + d + P.ϕ * ey) / 2) :=
    ((h11 d).2 _ _).2 ⟨⟨hey0, by rw [hpy]; exact hr0, by rw [hpy]; linarith⟩, hey1, rfl⟩
  have hcand : IsInvestCandidate P ⟨ex, ey, d, (1 + d + ex) / 2, (1 + d + P.ϕ * ey) / 2⟩ := by
    refine ⟨hgx, hgy, ?_⟩
    simp only [Benchmark.rhoX, Benchmark.rhoY]
    rw [hpx, hpy, Params.rhoXStar, Params.rhoYStar]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden.ne']
    ring
  exact ⟨_, hcand, (h32 _ hcand).1 hκ⟩

lemma p6_gap (k ϕ a z M : ℝ) (hk : 1 / 4 < k) (hϕ0 : 0 < ϕ) (hϕ1 : ϕ < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hz : z < 1 / 2)
    (hM : M = 16 * k * (16 * k ^ 2 - 3 * k - 5 * k * a + a) +
      (-3 * a + 8 * k * (3 - 16 * k + 10 * k * a)) * ϕ ^ 2 + (16 * k - 3) * (1 - a) * ϕ ^ 4)
    (hMpos : 0 < M) :
    (4 * k - 1) * (1 - a) * a * (4 * k - ϕ ^ 2) * (1 - ϕ ^ 2) *
        (16 * k * (2 * k - ((8 * k - ϕ ^ 2) * ((8 * k - 1) * (1 - 2 * z) + a) +
              ϕ ^ 2 * (1 - a) * (8 * k - 1)) /
            ((8 * k - ϕ ^ 2) * (8 * k - 1 - a) - ϕ ^ 2 * (1 - a) * (8 * k - 1)) * (6 * k - 1)) +
          ((16 * k - 3) * (((8 * k - ϕ ^ 2) * ((8 * k - 1) * (1 - 2 * z) + a) +
              ϕ ^ 2 * (1 - a) * (8 * k - 1)) /
            ((8 * k - ϕ ^ 2) * (8 * k - 1 - a) - ϕ ^ 2 * (1 - a) * (8 * k - 1))) - 1) * ϕ ^ 2) /
      ((8 * k - 1) * (8 * k - ϕ ^ 2) * M) <
    4 * k * a * (1 - z) * (1 - a) * (1 - ϕ ^ 2) /
      (32 * k ^ 2 + ϕ ^ 2 - 4 * k * (1 + 2 * ϕ ^ 2 + a * (1 - ϕ ^ 2))) := by
  have hq0 : 0 < ϕ ^ 2 := by positivity
  have hq1 : ϕ ^ 2 < 1 := by nlinarith
  have hB : 0 < 8 * k - ϕ ^ 2 := by nlinarith
  have hC : 0 < 8 * k - 1 := by linarith
  have hA : 0 < 4 * k - ϕ ^ 2 := by nlinarith
  have hD : 0 < (8 * k - ϕ ^ 2) * (8 * k - 1 - a) - ϕ ^ 2 * (1 - a) * (8 * k - 1) := by
    nlinarith [mul_pos (mul_pos hC (sub_pos.2 ha1)) (by nlinarith : (0:ℝ) < 8 * k - 2 * ϕ ^ 2),
      mul_pos ha0 (by linarith : (0:ℝ) < 8 * k - 2), hB]
  have hden : 0 < 32 * k ^ 2 + ϕ ^ 2 - 4 * k * (1 + 2 * ϕ ^ 2 + a * (1 - ϕ ^ 2)) := by nlinarith
  have hN : 0 < 48 * k ^ 2 - 8 * k * ϕ ^ 2 - 8 * k + ϕ ^ 2 -
      z * (80 * k ^ 2 - 16 * k * ϕ ^ 2 - 16 * k + 3 * ϕ ^ 2) := by
    have hc : 0 < 80 * k ^ 2 - 16 * k * ϕ ^ 2 - 16 * k + 3 * ϕ ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hk) (sub_pos.2 hk), mul_pos (sub_pos.2 hk) (sub_pos.2 hq1)]
    nlinarith [mul_lt_mul_of_pos_left hz hc]
  generalize hdS : ((8 * k - ϕ ^ 2) * ((8 * k - 1) * (1 - 2 * z) + a) +
      ϕ ^ 2 * (1 - a) * (8 * k - 1)) /
      ((8 * k - ϕ ^ 2) * (8 * k - 1 - a) - ϕ ^ 2 * (1 - a) * (8 * k - 1)) = dS
  have hdS' : dS * ((8 * k - ϕ ^ 2) * (8 * k - 1 - a) - ϕ ^ 2 * (1 - a) * (8 * k - 1)) =
      (8 * k - ϕ ^ 2) * ((8 * k - 1) * (1 - 2 * z) + a) + ϕ ^ 2 * (1 - a) * (8 * k - 1) := by
    rw [← hdS]; exact div_mul_cancel₀ _ hD.ne'
  have key : 4 * k * a * (1 - z) * (1 - a) * (1 - ϕ ^ 2) * ((8 * k - 1) * (8 * k - ϕ ^ 2)) * M -
      (32 * k ^ 2 + ϕ ^ 2 - 4 * k * (1 + 2 * ϕ ^ 2 + a * (1 - ϕ ^ 2))) *
        ((4 * k - 1) * (1 - a) * a * (4 * k - ϕ ^ 2) * (1 - ϕ ^ 2)) *
        (16 * k * (2 * k - dS * (6 * k - 1)) + ((16 * k - 3) * dS - 1) * ϕ ^ 2) =
      (32 * k ^ 2 + ϕ ^ 2 - 4 * k * (1 + 2 * ϕ ^ 2 + a * (1 - ϕ ^ 2))) *
        ((8 * k - 1) * (8 * k - ϕ ^ 2)) *
        (a * (1 - a) * (1 - ϕ ^ 2) * (48 * k ^ 2 - 8 * k * ϕ ^ 2 - 8 * k + ϕ ^ 2 -
          z * (80 * k ^ 2 - 16 * k * ϕ ^ 2 - 16 * k + 3 * ϕ ^ 2))) := by
    linear_combination (a * (a - 1) * (ϕ ^ 2 - 4 * k) * (4 * k - 1) * (ϕ ^ 2 - 1) *
      (-96 * k ^ 2 + 16 * k * ϕ ^ 2 + 16 * k - 3 * ϕ ^ 2) / 2) * hdS' +
      (4 * k * a * (1 - z) * (1 - a) * (1 - ϕ ^ 2) * ((8 * k - 1) * (8 * k - ϕ ^ 2))) * hM
  have hR : 0 < (32 * k ^ 2 + ϕ ^ 2 - 4 * k * (1 + 2 * ϕ ^ 2 + a * (1 - ϕ ^ 2))) *
        ((8 * k - 1) * (8 * k - ϕ ^ 2)) *
        (a * (1 - a) * (1 - ϕ ^ 2) * (48 * k ^ 2 - 8 * k * ϕ ^ 2 - 8 * k + ϕ ^ 2 -
          z * (80 * k ^ 2 - 16 * k * ϕ ^ 2 - 16 * k + 3 * ϕ ^ 2))) := by
    have := sub_pos.2 ha1
    have := sub_pos.2 hq1
    positivity
  rw [div_lt_div_iff₀ (by positivity) hden]
  linarith

lemma p6_bench_unique (P : Params) (hP : P.Valid) (b b' : Benchmark)
    (hb : IsInvestCandidate P b) (hb' : IsInvestCandidate P b') : b' = b := by
  have h11 := eq_11 P hP
  obtain ⟨hd, hx, hy⟩ := eq_26_27 P hP b hb
  obtain ⟨hd', hx', hy'⟩ := eq_26_27 P hP b' hb'
  have rx := (((h11 b.d).1 _ _).1 hb.1).2.2
  have ry := (((h11 b.d).2 _ _).1 hb.2.1).2.2
  have rx' := (((h11 b'.d).1 _ _).1 hb'.1).2.2
  have ry' := (((h11 b'.d).2 _ _).1 hb'.2.1).2.2
  have e1 : b'.ex = b.ex := by rw [hx', hx]
  have e2 : b'.ey = b.ey := by rw [hy', hy]
  have e3 : b'.d = b.d := by rw [hd', hd]
  ext
  · exact e1
  · exact e2
  · exact e3
  · rw [rx', rx, e1, e3]
  · rw [ry', ry, e2, e3]

/-- The policy outcome at transfer `s`: the cutoffs (51)–(52) and the efforts and rewards of (11). -/
noncomputable def p6_sigma (P : Params) (s : ℝ) : PolicyOutcome :=
  ⟨(1 + P.dX s) / (8 * P.k - 1), (1 + P.dY s) * P.ϕ / (8 * P.k - P.ϕ ^ 2), P.dX s, P.dY s,
    (1 + P.dX s + (1 + P.dX s) / (8 * P.k - 1)) / 2,
    (1 + P.dY s + P.ϕ * ((1 + P.dY s) * P.ϕ / (8 * P.k - P.ϕ ^ 2))) / 2⟩

lemma p6_policy (P : Params) (hP : P.Valid) (hκ : P.κ ≤ P.kappaStar) (b : Benchmark)
    (hb : IsInvestCandidate P b) (s : ℝ) (hs : Feasible P b s) :
    IsPolicyEq P b s (p6_sigma P s) ∧ (p6_sigma P s).rhoX = b.rhoX - s / P.α ∧
      (p6_sigma P s).rhoY P = b.rhoY P + s / (1 - P.α) := by
  have h11 := eq_11 P hP
  obtain ⟨hd, hbx, -⟩ := eq_26_27 P hP b hb
  obtain ⟨hmx, hex, hrx⟩ := ((h11 b.d).1 _ _).1 hb.1
  obtain ⟨hmy, hey, hry⟩ := ((h11 b.d).2 _ _).1 hb.2.1
  have hρx : b.rhoX = (1 - b.d + b.ex) / 2 := p6_admit _ _ hmx.2.1 hmx.2.2
  have hρy : b.rhoY P = (1 - b.d + P.ϕ * b.ey) / 2 := p6_admit _ _ hmy.2.1 hmy.2.2
  have hρx1 : b.rhoX < 1 := hmx.2.2
  have hρy0 : 0 < b.rhoY P := hmy.2.1
  have hclr := hb.2.2
  obtain ⟨hs0, hs1, hs2⟩ := hs
  have hkst : P.kappaStar = P.k * (1 - P.ϕ ^ 2) * b.ex ^ 2 := by
    obtain ⟨hk, hϕ0, hϕ1, hα0, hα1, -, -, hz⟩ := hP
    have hB : 0 < 8 * P.k - P.ϕ ^ 2 := by nlinarith
    have hC : 0 < 8 * P.k - 1 := by linarith
    have hD : 0 < (8 * P.k - P.ϕ ^ 2) * (8 * P.k - 1 - P.α) -
        P.ϕ ^ 2 * (1 - P.α) * (8 * P.k - 1) := by
      nlinarith [mul_pos (mul_pos hC (sub_pos.2 hα1)) (by nlinarith : (0:ℝ) < 8 * P.k - 2 * P.ϕ ^ 2),
        mul_pos hα0 (by linarith : (0:ℝ) < 8 * P.k - 2), hB]
    have h2 : P.ϕ ^ 2 + 4 * P.k * (8 * P.k - 1 - P.α - (2 - P.α) * P.ϕ ^ 2) =
        ((8 * P.k - P.ϕ ^ 2) * (8 * P.k - 1 - P.α) -
          P.ϕ ^ 2 * (1 - P.α) * (8 * P.k - 1)) / 2 := by ring
    rw [Params.kappaStar, hbx, h2]
    field_simp
  obtain ⟨hk, hϕ0, hϕ1, hα0, hα1, -, -, hz⟩ := hP
  have hB : 0 < 8 * P.k - P.ϕ ^ 2 := by nlinarith
  have hC : 0 < 8 * P.k - 1 := by linarith
  have hA : 0 < 4 * P.k - P.ϕ ^ 2 := by nlinarith
  have hk1 : 0 < 4 * P.k - 1 := by linarith
  have hα1' : 0 < 1 - P.α := sub_pos.2 hα1
  have hsx : s / P.α < b.rhoX := by rw [div_lt_iff₀ hα0]; linarith
  have hsy : s / (1 - P.α) < 1 - b.rhoY P := by rw [div_lt_iff₀ hα1']; linarith
  have hsx0 : 0 ≤ s / P.α := div_nonneg hs0 hα0.le
  have hsy0 : 0 ≤ s / (1 - P.α) := div_nonneg hs0 hα1'.le
  -- type x
  have hdx : P.dX s = b.d + s * (8 * P.k - 1) / (P.α * (4 * P.k - 1)) := by
    rw [Params.dX, hd]
  have hdxge : b.d ≤ P.dX s := by
    have : 0 ≤ s * (8 * P.k - 1) / (P.α * (4 * P.k - 1)) := by positivity
    rw [hdx]; linarith
  have hlinx : (1 - P.dX s + (1 + P.dX s) / (8 * P.k - 1)) / 2 = b.rhoX - s / P.α := by
    have e1 : s * (8 * P.k - 1) / (P.α * (4 * P.k - 1)) =
        (8 * P.k - 1) * (s / (P.α * (4 * P.k - 1))) := by ring
    have e2 : s / P.α = (4 * P.k - 1) * (s / (P.α * (4 * P.k - 1))) := by
      field_simp
    rw [hρx, hdx, hex, e1, e2]; field_simp; ring
  have habsx : |P.dX s - (1 + P.dX s) / (8 * P.k - 1)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hpx : admitProb ((1 + P.dX s) / (8 * P.k - 1)) (P.dX s) = b.rhoX - s / P.α := by
    rw [eq_4 _ _ habsx, hlinx]
  have hexge : b.ex ≤ (1 + P.dX s) / (8 * P.k - 1) := by
    rw [hex]; gcongr
  have hex0 : 0 ≤ b.ex := hmx.1
  have hgx : InvestGroup P ((1 + P.dX s) / (8 * P.k - 1)) (P.dX s)
      ((1 + P.dX s + (1 + P.dX s) / (8 * P.k - 1)) / 2) :=
    ((h11 _).1 _ _).2 ⟨⟨hex0.trans hexge, by rw [hpx]; linarith, by rw [hpx]; linarith⟩,
      rfl, rfl⟩
  -- type y
  have hdy : P.dY s = b.d - s * (8 * P.k - P.ϕ ^ 2) / ((1 - P.α) * (4 * P.k - P.ϕ ^ 2)) := by
    rw [Params.dY, hd]
  have hliny : (1 - P.dY s + P.ϕ * ((1 + P.dY s) * P.ϕ / (8 * P.k - P.ϕ ^ 2))) / 2 =
      b.rhoY P + s / (1 - P.α) := by
    have e1 : s * (8 * P.k - P.ϕ ^ 2) / ((1 - P.α) * (4 * P.k - P.ϕ ^ 2)) =
        (8 * P.k - P.ϕ ^ 2) * (s / ((1 - P.α) * (4 * P.k - P.ϕ ^ 2))) := by ring
    have e2 : s / (1 - P.α) = (4 * P.k - P.ϕ ^ 2) * (s / ((1 - P.α) * (4 * P.k - P.ϕ ^ 2))) := by
      field_simp
    rw [hρy, hdy, hey, e1, e2]; field_simp; ring
  have habsy : |P.dY s - P.ϕ * ((1 + P.dY s) * P.ϕ / (8 * P.k - P.ϕ ^ 2))| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hpy : admitProb (P.ϕ * ((1 + P.dY s) * P.ϕ / (8 * P.k - P.ϕ ^ 2))) (P.dY s) =
      b.rhoY P + s / (1 - P.α) := by
    rw [eq_4 _ _ habsy, hliny]
  have hey0 : 0 ≤ (1 + P.dY s) * P.ϕ / (8 * P.k - P.ϕ ^ 2) := by
    have hkey : P.ϕ * ((1 + P.dY s) * P.ϕ / (8 * P.k - P.ϕ ^ 2)) - (1 + P.dY s) =
        -(1 + P.dY s) * (8 * P.k - 2 * P.ϕ ^ 2) / (8 * P.k - P.ϕ ^ 2) := by
      field_simp; ring
    by_contra hneg
    have h1 : 1 + P.dY s < 0 := by
      by_contra h
      exact hneg (div_nonneg (mul_nonneg (not_lt.1 h) hϕ0.le) hB.le)
    have : 0 < -(1 + P.dY s) * (8 * P.k - 2 * P.ϕ ^ 2) / (8 * P.k - P.ϕ ^ 2) :=
      div_pos (mul_pos (by linarith) (by linarith)) hB
    linarith
  have hgy : PlainGroup P ((1 + P.dY s) * P.ϕ / (8 * P.k - P.ϕ ^ 2)) (P.dY s)
      ((1 + P.dY s + P.ϕ * ((1 + P.dY s) * P.ϕ / (8 * P.k - P.ϕ ^ 2))) / 2) :=
    ((h11 _).2 _ _).2 ⟨⟨hey0, by rw [hpy]; linarith, by rw [hpy]; linarith⟩, rfl, rfl⟩
  -- investing stays optimal
  have hopt : InvestOptimal P (P.dX s) ((1 + P.dX s + (1 + P.dX s) / (8 * P.k - 1)) / 2)
      ((1 + P.dX s) / (8 * P.k - 1)) := by
    intro e he
    simp only [payoffPlain, payoffInvest]
    rw [p6_admit _ _ he.2.1 he.2.2, hpx, ← hlinx]
    set x := (1 + P.dX s) / (8 * P.k - 1) with hxdef
    have hdxx : P.dX s = (8 * P.k - 1) * x - 1 := by rw [hxdef]; field_simp; ring
    rw [hdxx]
    have hk0 : 0 < P.k := by linarith
    have hsq : 0 ≤ P.k * (e - P.ϕ * x) ^ 2 := by positivity
    have hmono : P.k * (1 - P.ϕ ^ 2) * b.ex ^ 2 ≤ P.k * (1 - P.ϕ ^ 2) * x ^ 2 := by
      have : 0 < 1 - P.ϕ ^ 2 := sub_pos.2 (pow_lt_one₀ hϕ0.le hϕ1 two_ne_zero)
      gcongr
    have hid : (1 - ((8 * P.k - 1) * x - 1) + x) / 2 * ((1 + ((8 * P.k - 1) * x - 1) + x) / 2) -
        P.k * x ^ 2 - P.κ -
        ((1 - ((8 * P.k - 1) * x - 1) + P.ϕ * e) / 2 * ((1 + ((8 * P.k - 1) * x - 1) + x) / 2) -
          P.k * e ^ 2) =
        P.k * (1 - P.ϕ ^ 2) * x ^ 2 - P.κ + P.k * (e - P.ϕ * x) ^ 2 := by
      field_simp; ring
    linarith only [hid, hsq, hmono, hκ, hkst]
  refine ⟨⟨hgx, hgy, hopt, ?_, ?_, ?_⟩, hpx, hpy⟩
  · simp only [PolicyOutcome.rhoX, PolicyOutcome.rhoY, p6_sigma]
    rw [hpx, hpy, hclr]
    field_simp
    ring
  · simp only [PolicyOutcome.rhoX, p6_sigma]
    rw [hpx]; field_simp; ring
  · simp only [PolicyOutcome.rhoY, p6_sigma]
    rw [hpy]; field_simp; ring

theorem p6_main (P : Params) (hP : P.Valid) (hκ : P.κ < P.kappaStar) :
    ∃ b : Benchmark, IsInvestBenchmark P b ∧ (∀ b', IsInvestBenchmark P b' → b' = b) ∧
      ∃ σ : ℝ → PolicyOutcome,
        (∀ s, Feasible P b s → IsPolicyEq P b s (σ s)) ∧
        (∀ s o, Feasible P b s → IsPolicyEq P b s o → o = σ s) ∧
        Feasible P b P.sZero ∧ EI P (σ P.sZero) = 0 ∧
        (∀ s, Feasible P b s → s ≠ P.sZero → 0 < |EI P (σ s)|) ∧
        ∃ sstar, Feasible P b sstar ∧
          (∀ s, Feasible P b s → s ≠ sstar → welfare P (σ s) < welfare P (σ sstar)) ∧
          sstar < P.sZero := by
  obtain ⟨b, hb⟩ := p6_exists P hP hκ.le
  have hc := hb.1
  have h11 := eq_11 P hP
  obtain ⟨hρy0, hρyx, hρx1, h28⟩ := eq_28 P hP
  obtain ⟨hbX, hbY⟩ := h28 b hc
  have h47 := eq_47 P hP b hc
  have h5 := proposition_5 P hP b hc
  have hmu2 := (eq_56 P hP b hc).1
  have hpol := p6_policy P hP hκ.le b hc
  have hclr := hc.2.2
  have hα0 := hP.2.2.2.1
  have hα1 := hP.2.2.2.2.1
  have hzlo := hP.2.2.2.2.2.2.1
  have hz := hP.2.2.2.2.2.2.2
  have hα1' : 0 < 1 - P.α := sub_pos.2 hα1
  have hz0 : 0 < P.z := by
    refine lt_trans (div_pos ?_ ?_) hzlo
    · have := sub_pos.2 (pow_lt_one₀ hP.2.1.le hP.2.2.1 two_ne_zero)
      have := hP.1
      have : 0 < P.k := by linarith
      positivity
    · have := hP.1
      have : 0 < 4 * P.k - P.ϕ ^ 2 := by
        have := pow_lt_one₀ hP.2.1.le hP.2.2.1 two_ne_zero
        linarith
      exact mul_pos (by linarith) this
  have hs0 : P.sZero = P.α * (1 - P.α) * (b.rhoX - b.rhoY P) := by
    rw [Params.sZero, h47]; ring
  have hgap : 0 < b.rhoX - b.rhoY P := by rw [hbX, hbY]; linarith
  have hs0pos : 0 < P.sZero := by rw [hs0]; positivity
  have hEI : ∀ s, Feasible P b s →
      EI P (p6_sigma P s) * (P.α * (1 - P.α)) = P.sZero - s := by
    intro s hs
    obtain ⟨-, hx, hy⟩ := hpol s hs
    simp only [EI]
    rw [hx, hy, hs0]
    field_simp
    ring
  have hF0 : Feasible P b P.sZero := by
    refine ⟨hs0pos.le, ?_, ?_⟩
    · have : P.α * b.rhoX - P.sZero = P.α * P.z := by
        rw [hs0, hclr]; ring
      have := mul_pos hα0 hz0
      linarith
    · have : (1 - P.α) * (1 - b.rhoY P) - P.sZero = (1 - P.α) * (1 - P.z) := by
        rw [hs0, hclr]; ring
      have := mul_pos hα1' (by linarith : (0:ℝ) < 1 - P.z)
      linarith
  refine ⟨b, hb, fun b' hb' => p6_bench_unique P hP b b' hc hb'.1, p6_sigma P,
    fun s hs => (hpol s hs).1, ?_, hF0, ?_, ?_, P.sStar, h5.1, ?_, ?_⟩
  · intro s o hs ho
    obtain ⟨hdx, hdy⟩ := eq_51_52 P hP b hc s o ho
    obtain ⟨-, hex, hrx⟩ := ((h11 o.dx).1 _ _).1 ho.1
    obtain ⟨-, hey, hry⟩ := ((h11 o.dy).2 _ _).1 ho.2.1
    simp only [p6_sigma]
    ext
    · simp only; rw [hex, hdx]
    · simp only; rw [hey, hdy]
    · exact hdx
    · exact hdy
    · simp only; rw [hrx, hex, hdx]
    · simp only; rw [hry, hey, hdy]
  · have h := hEI _ hF0
    rw [sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (mul_pos hα0 hα1').ne'
  · intro s hs hne
    apply abs_pos.2
    intro h0
    have h := hEI s hs
    rw [h0, zero_mul] at h
    exact hne (by linarith)
  · intro s hs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h5.2.2.2.1 _ _ _ _ hs h5.1 (hpol s hs).1 (hpol _ h5.1).1 hlt le_rfl
    · exact h5.2.2.2.2 _ _ _ _ h5.1 hs (hpol _ h5.1).1 (hpol s hs).1 le_rfl hgt
  · rw [Params.sStar]
    refine max_lt hs0pos ?_
    rw [Params.sVertex, Params.mu1, Params.dStar, Params.sZero]
    obtain ⟨hk, hϕ0, hϕ1, -, -, -, -, -⟩ := hP
    exact p6_gap P.k P.ϕ P.α P.z P.mu2 hk hϕ0 hϕ1 hα0 hα1 hz rfl hmu2

end ReservationPolicy

theorem solution (P : ReservationPolicy.Params) (hP : P.Valid) (hκ : P.κ < P.kappaStar) :
    ∃ b : ReservationPolicy.Benchmark, ReservationPolicy.IsInvestBenchmark P b ∧
      (∀ b', ReservationPolicy.IsInvestBenchmark P b' → b' = b) ∧
      ∃ σ : ℝ → ReservationPolicy.PolicyOutcome,
        (∀ s, ReservationPolicy.Feasible P b s → ReservationPolicy.IsPolicyEq P b s (σ s)) ∧
        (∀ s o, ReservationPolicy.Feasible P b s → ReservationPolicy.IsPolicyEq P b s o →
          o = σ s) ∧
        ReservationPolicy.Feasible P b P.sZero ∧ ReservationPolicy.EI P (σ P.sZero) = 0 ∧
        (∀ s, ReservationPolicy.Feasible P b s → s ≠ P.sZero →
          0 < |ReservationPolicy.EI P (σ s)|) ∧
        ∃ sstar, ReservationPolicy.Feasible P b sstar ∧
          (∀ s, ReservationPolicy.Feasible P b s → s ≠ sstar →
            ReservationPolicy.welfare P (σ s) < ReservationPolicy.welfare P (σ sstar)) ∧
          sstar < P.sZero :=
  ReservationPolicy.p6_main P hP hκ
