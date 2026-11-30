-- Prove2me | solution 1 for HitRunGaps.Spectral.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:00:13.769133+00:00
-- url     : https://prove2.me/submissions/c595d11b-9922-4d6b-983d-78aa50ce2454

import Theorems.hex_a8.hex_4d.Thm_HitRunGaps_Spectral_KV_kls_bridge
import Theorems.hex_2f.hex_62.Thm_HitRunGaps_Spectral_KV_width_bound
import Theorems.hex_d8.hex_3f.Thm_HitRunGaps_Spectral_KV_cert_of_geometry
import Theorems.hex_8d.hex_ea.Thm_HitRunGaps_Spectral_KV_hitRun_gap_of_cert
import Theorems.hex_b3.hex_5e.Thm_HitRunGaps_Spectral_KV_coordinate_gap_of_cert

open MeasureTheory
noncomputable section

open HitRunGaps.Spectral HitRunGaps.Spectral.KV in
theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n →
    ∀ K : Set (Space n), UnitBody K →
    ∀ b : OrthonormalBasis (Fin n) ℝ (Space n),
      (0 < poincare K ∧ poincare K < ⊤ ∧ 0 < covarianceNorm K ∧ covarianceNorm K < ⊤) ∧
      ENNReal.ofReal c / ((n : ENNReal) ^ 2 * poincare K) ≤ hitRunGap K ∧
      ENNReal.ofReal c / ((n : ENNReal) ^ 2 * covarianceNorm K) ≤
        1 / ((n : ENNReal) ^ 2 * poincare K) ∧
      ENNReal.ofReal c / ((n : ENNReal) ^ 3 * poincare K) ≤ coordinateGap K b ∧
      ENNReal.ofReal c / ((n : ENNReal) ^ 3 * covarianceNorm K) ≤
        1 / ((n : ENNReal) ^ 3 * poincare K) := by
  obtain ⟨C1, hC1, hkls⟩ := kls_bridge
  set K0 : ℝ := 528512 with hK0
  refine ⟨min (1 / (6 * K0)) (min (1 / (2 * K0)) (1 / C1)), by positivity, ?_⟩
  intro n hn K hK b
  obtain ⟨hopen, hbdd, hconv, c, hball⟩ := hK
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hcK : c ∈ K := hball (Metric.mem_ball_self one_pos)
  have hne : K.Nonempty := ⟨c, hcK⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  -- a point at distance 1/2 from c
  set e : Space n := EuclideanSpace.single ⟨0, hn1⟩ (1 : ℝ) with he
  have hen : ‖e‖ = 1 := by simp [he]
  set x : Space n := c + (1 / 2 : ℝ) • e with hx
  have hxc : ‖x - c‖ = 1 / 2 := by
    simp [hx, norm_smul, hen]
  have hxK : x ∈ K := hball (by rw [Metric.mem_ball, dist_eq_norm, hxc]; norm_num)
  obtain ⟨hwP, hwS⟩ := width_bound hn1 hopen hbdd hconv hxK hcK
  rw [hxc] at hwP hwS
  have hquarter : ENNReal.ofReal ((1 / 2 : ℝ) ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; norm_num
  have hPpos : 0 < poincare K := by
    rcases eq_or_ne (poincare K) 0 with h0 | h0
    · rw [h0, mul_zero] at hwP; exact absurd (le_antisymm hwP bot_le) hquarter
    · exact pos_iff_ne_zero.mpr h0
  have hSpos : 0 < covarianceNorm K := by
    rcases eq_or_ne (covarianceNorm K) 0 with h0 | h0
    · rw [h0, mul_zero] at hwS; exact absurd (le_antisymm hwS bot_le) hquarter
    · exact pos_iff_ne_zero.mpr h0
  have hStop : covarianceNorm K < ⊤ := by
    unfold covarianceNorm; exact ENNReal.ofReal_lt_top
  have hbr := hkls n hn1 K hopen hbdd hconv hne
  have hPtop : poincare K < ⊤ :=
    lt_of_le_of_lt hbr (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hStop)
  refine ⟨⟨hPpos, hPtop, hSpos, hStop⟩, ?_⟩
  -- real versions
  set P : ℝ := (poincare K).toReal with hPdef
  set S : ℝ := (covarianceNorm K).toReal with hSdef
  have hPeq : poincare K = ENNReal.ofReal P := (ENNReal.ofReal_toReal hPtop.ne).symm
  have hSeq : covarianceNorm K = ENNReal.ofReal S := (ENNReal.ofReal_toReal hStop.ne).symm
  have hP : 0 < P := ENNReal.toReal_pos hPpos.ne' hPtop.ne
  have hS : 0 < S := ENNReal.toReal_pos hSpos.ne' hStop.ne
  have hnE2 : ((n : ENNReal) ^ 2) = ENNReal.ofReal ((n : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_pow hnpos.le, ENNReal.ofReal_natCast]
  have hnE3 : ((n : ENNReal) ^ 3) = ENNReal.ofReal ((n : ℝ) ^ 3) := by
    rw [ENNReal.ofReal_pow hnpos.le, ENNReal.ofReal_natCast]
  have h1024 : (1024 : ENNReal) = ENNReal.ofReal 1024 := by norm_num
  -- lower bound 1/4 ≤ 1024 n² P
  have hlow : (1 / 2 : ℝ) ^ 2 ≤ 1024 * (n : ℝ) ^ 2 * P := by
    rw [hPeq, hnE2, h1024, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)] at hwP
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hwP
  -- diameter bound
  set D : ℝ := Real.sqrt (1024 * (n : ℝ) ^ 2 * P) with hD
  have hDsq : D ^ 2 = 1024 * (n : ℝ) ^ 2 * P := Real.sq_sqrt (by positivity)
  have hKD : K ⊆ Metric.closedBall c D := by
    intro y hy
    obtain ⟨hy1, -⟩ := width_bound hn1 hopen hbdd hconv hy hcK
    rw [hPeq, hnE2, h1024, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)] at hy1
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hy1
    rw [Metric.mem_closedBall, dist_eq_norm, hD]
    exact Real.le_sqrt_of_sq_le this
  have hcert := cert_of_geometry hn1 hopen hbdd hconv one_pos hball hKD hP.le hPeq.le
  set A : ℝ := 1 + 4 * (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / 1 ^ 2 with hA
  have hApos : 0 < A := by rw [hA]; positivity
  have hAle : A ≤ K0 * (n : ℝ) ^ 2 * P := by
    rw [hA, hDsq, hK0]; nlinarith
  have hc1 : min (1 / (6 * K0)) (min (1 / (2 * K0)) (1 / C1)) ≤ 1 / (6 * K0) := min_le_left _ _
  have hc2 : min (1 / (6 * K0)) (min (1 / (2 * K0)) (1 / C1)) ≤ 1 / (2 * K0) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : min (1 / (6 * K0)) (min (1 / (2 * K0)) (1 / C1)) ≤ 1 / C1 :=
    (min_le_right _ _).trans (min_le_right _ _)
  set cc := min (1 / (6 * K0)) (min (1 / (2 * K0)) (1 / C1)) with hcc
  have hccpos : 0 < cc := by rw [hcc]; positivity
  have hK0pos : (0 : ℝ) < K0 := by rw [hK0]; norm_num
  -- real covariance comparison: P ≤ C1 S
  have hPS : P ≤ C1 * S := by
    rw [hPeq, hSeq, ← ENNReal.ofReal_mul hC1.le] at hbr
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbr
  have hHR := hitRun_gap_of_cert hn1 hopen hbdd hconv hne hApos one_pos hcert
  have hCH := coordinate_gap_of_cert hn1 hopen hbdd hconv hne hApos one_pos hcert b
  have hdiv : ∀ (a b : ℝ), 0 < b → ENNReal.ofReal a / ENNReal.ofReal b = ENNReal.ofReal (a / b) :=
    fun a b hb => (ENNReal.ofReal_div_of_pos hb).symm
  have hone : (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hPeq, hnE2, ← ENNReal.ofReal_mul (by positivity), hdiv _ _ (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hHR
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : cc * (6 * K0) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc1 (by positivity : (0:ℝ) ≤ 6 * K0)
      rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
    have h6 : cc * (6 * 1 * A * 1) ≤ cc * (6 * (K0 * (n : ℝ) ^ 2 * P)) := by
      apply mul_le_mul_of_nonneg_left _ hccpos.le; linarith
    nlinarith
  · rw [hPeq, hSeq, hnE2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hdiv _ _ (by positivity), hone,
      hdiv _ _ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : cc * C1 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc3 hC1.le
      rwa [one_div, inv_mul_cancel₀ hC1.ne'] at this
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hPS hccpos.le]
  · rw [hPeq, hnE3, ← ENNReal.ofReal_mul (by positivity), hdiv _ _ (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hCH
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : cc * (2 * K0) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc2 (by positivity : (0:ℝ) ≤ 2 * K0)
      rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
    have h6 : cc * (2 * (n : ℝ) * A * 1) ≤ cc * (2 * (n : ℝ) * (K0 * (n : ℝ) ^ 2 * P)) := by
      apply mul_le_mul_of_nonneg_left _ hccpos.le
      have := mul_le_mul_of_nonneg_left hAle (by positivity : (0:ℝ) ≤ 2 * (n : ℝ))
      linarith
    have h7 : cc * (2 * K0) * ((n:ℝ)^3 * P) ≤ 1 * ((n:ℝ)^3 * P) :=
      mul_le_mul_of_nonneg_right this (by positivity)
    linarith [h6, h7, show cc * (2 * (n:ℝ) * (K0 * (n:ℝ)^2 * P)) = cc * (2 * K0) * ((n:ℝ)^3 * P) by ring]
  · rw [hPeq, hSeq, hnE3, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hdiv _ _ (by positivity), hone,
      hdiv _ _ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : cc * C1 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc3 hC1.le
      rwa [one_div, inv_mul_cancel₀ hC1.ne'] at this
    have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have h8 : cc * P ≤ S := by
      have h9 := mul_le_mul_of_nonneg_left hPS hccpos.le
      have h10 := mul_le_mul_of_nonneg_right this hS.le
      linarith [show cc * (C1 * S) = cc * C1 * S by ring]
    have h11 := mul_le_mul_of_nonneg_left h8 hn3.le
    linarith [show cc * ((n:ℝ)^3 * P) = (n:ℝ)^3 * (cc * P) by ring]
