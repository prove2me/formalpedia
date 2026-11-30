-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.section4_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:06.522859+00:00
-- url     : https://prove2.me/submissions/ad845788-f3ee-4e26-a014-1e1b15b2f0d6

import Mathlib
import Definitions.hex_e7.hex_d5.Def_SubsetSumPartialMatch_SubsetSum_Entropy

namespace SubsetSumPartialMatch.SubsetSum.NumS4

open Real

/-- `x (log u - log x + log c) ≤ u c - x` (from `log z ≤ z - 1`). -/
lemma term_le {u x c : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hc : 0 < c) :
    x * (Real.log u - Real.log x + Real.log c) ≤ u * c - x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp; nlinarith
  · have hu : 0 < u := lt_of_lt_of_le h hxu
    have e : Real.log u - Real.log x + Real.log c = Real.log (u * c / x) := by
      rw [Real.log_div (by positivity) h.ne', Real.log_mul hu.ne' hc.ne']; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos (show 0 < u * c / x by positivity)
    have h2 : x * Real.log (u * c / x) ≤ x * (u * c / x - 1) :=
      mul_le_mul_of_nonneg_left this h.le
    have h3 : x * (u * c / x - 1) = u * c - x := by field_simp
    linarith

/-- Tangent-plane (Gibbs) inequality for the generalized entropy: for `p, q > 0` with
`p + q = 1` and `0 ≤ v ≤ u`, `h(u,v) ln 2 ≤ -u ln q + v (ln q - ln p)`. -/
lemma hgen_tangent {u v p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hv : 0 ≤ v) (hvu : v ≤ u) :
    hgen u v * Real.log 2 ≤ u * (-Real.log q) + v * (Real.log q - Real.log p) := by
  have e : hgen u v * Real.log 2 =
      u * Real.log u - v * Real.log v - (u - v) * Real.log (u - v) := by
    unfold hgen xlog2 Real.logb; field_simp
  rw [e]
  have h1 := term_le hv hvu hp
  have h2 := term_le (sub_nonneg.2 hvu) (by linarith : u - v ≤ u) hq
  have e2 : u * Real.log u = v * Real.log u + (u - v) * Real.log u := by ring
  nlinarith [h1, h2, e2]

/-- Taylor bound for `log` after a power-of-two shift. -/
lemma log_shift_bound (x y : ℝ) (k : ℤ) (n : ℕ) (hx : 0 < x) (hxy : x * 2 ^ k = 1 - y)
    (hy : |y| < 1) :
    |Real.log x + k * Real.log 2 + ∑ i ∈ Finset.range n, y ^ (i + 1) / (i + 1)| ≤
      |y| ^ (n + 1) / (1 - |y|) := by
  have h := Real.abs_log_sub_add_sum_range_le hy n
  have : Real.log (1 - y) = Real.log x + k * Real.log 2 := by
    rw [← hxy, Real.log_mul hx.ne' (by positivity), Real.log_zpow]
  rw [this] at h
  convert h using 2; ring

lemma atom_L2 : (287209 / 414355 - 1 / 10 ^ 10 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ 287209 / 414355 + 1 / 10 ^ 10 := by
  have := Real.log_two_near_10
  obtain ⟨h1, h2⟩ := abs_le.mp this
  constructor <;> linarith

lemma atom_L3 : (-((2876820724517811:ℝ)/10000000000000000)) ≤ Real.log (3:ℝ) + (-2:ℝ) * Real.log 2 ∧
    Real.log (3:ℝ) + (-2:ℝ) * Real.log 2 ≤ (-((179801295282363:ℝ)/625000000000000)) := by
  have h := log_shift_bound (3:ℝ) ((1:ℝ)/4) (-2:ℤ) 28 (by norm_num) (by norm_num)
    (by norm_num [abs_of_pos])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h1 h2
  constructor <;> linarith

lemma atom_Lp1 : ((2143087493517069:ℝ)/10000000000000000) ≤ Real.log ((69694039:ℝ)/900000000) + (4:ℝ) * Real.log 2 ∧
    Real.log ((69694039:ℝ)/900000000) + (4:ℝ) * Real.log 2 ≤ ((133942968344817:ℝ)/625000000000000) := by
  have h := log_shift_bound ((69694039:ℝ)/900000000) (-((13444039:ℝ)/56250000)) (4:ℤ) 27 (by norm_num) (by norm_num)
    (by norm_num [abs_of_neg])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_neg] at h1 h2
  constructor <;> linarith

lemma atom_Lq1 : (-((40300251374663:ℝ)/500000000000000)) ≤ Real.log ((830305961:ℝ)/900000000) + (0:ℝ) * Real.log 2 ∧
    Real.log ((830305961:ℝ)/900000000) + (0:ℝ) * Real.log 2 ≤ (-((806005027493257:ℝ)/10000000000000000)) := by
  have h := log_shift_bound ((830305961:ℝ)/900000000) ((69694039:ℝ)/900000000) (0:ℤ) 15 (by norm_num) (by norm_num)
    (by norm_num [abs_of_pos])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h1 h2
  constructor <;> linarith

lemma atom_Lp3 : (-((907287703448547:ℝ)/5000000000000000)) ≤ Real.log ((31694039:ℝ)/38000000) + (0:ℝ) * Real.log 2 ∧
    Real.log ((31694039:ℝ)/38000000) + (0:ℝ) * Real.log 2 ≤ (-((1814575406897091:ℝ)/10000000000000000)) := by
  have h := log_shift_bound ((31694039:ℝ)/38000000) ((6305961:ℝ)/38000000) (0:ℤ) 21 (by norm_num) (by norm_num)
    (by norm_num [abs_of_pos])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h1 h2
  constructor <;> linarith

lemma atom_Lq3 : ((141675379235543:ℝ)/500000000000000) ≤ Real.log ((6305961:ℝ)/38000000) + (3:ℝ) * Real.log 2 ∧
    Real.log ((6305961:ℝ)/38000000) + (3:ℝ) * Real.log 2 ≤ ((2833507584710863:ℝ)/10000000000000000) := by
  have h := log_shift_bound ((6305961:ℝ)/38000000) (-((1555961:ℝ)/4750000)) (3:ℤ) 35 (by norm_num) (by norm_num)
    (by norm_num [abs_of_neg])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_neg] at h1 h2
  constructor <;> linarith

lemma atom_Lr : ((1504636496009007:ℝ)/5000000000000000) ≤ Real.log ((19:ℝ)/225) + (4:ℝ) * Real.log 2 ∧
    Real.log ((19:ℝ)/225) + (4:ℝ) * Real.log 2 ≤ ((3009272992018017:ℝ)/10000000000000000) := by
  have h := log_shift_bound ((19:ℝ)/225) (-((79:ℝ)/225)) (4:ℤ) 37 (by norm_num) (by norm_num)
    (by norm_num [abs_of_neg])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_neg] at h1 h2
  constructor <;> linarith

lemma atom_Lrq : (-((110280291768549:ℝ)/1250000000000000)) ≤ Real.log ((206:ℝ)/225) + (0:ℝ) * Real.log 2 ∧
    Real.log ((206:ℝ)/225) + (0:ℝ) * Real.log 2 ≤ (-((882242334148389:ℝ)/10000000000000000)) := by
  have h := log_shift_bound ((206:ℝ)/225) ((19:ℝ)/225) (0:ℤ) 15 (by norm_num) (by norm_num)
    (by norm_num [abs_of_pos])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h1 h2
  constructor <;> linarith

lemma atom_Lb : (-((22601861630373:ℝ)/2500000000000000)) ≤ Real.log ((991:ℝ)/1000) + (0:ℝ) * Real.log 2 ∧
    Real.log ((991:ℝ)/1000) + (0:ℝ) * Real.log 2 ≤ (-((90407446521489:ℝ)/10000000000000000)) := by
  have h := log_shift_bound ((991:ℝ)/1000) ((9:ℝ)/1000) (0:ℤ) 8 (by norm_num) (by norm_num)
    (by norm_num [abs_of_pos])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h1 h2
  constructor <;> linarith

lemma atom_L1b : ((707497811368497:ℝ)/5000000000000000) ≤ Real.log ((9:ℝ)/1000) + (7:ℝ) * Real.log 2 ∧
    Real.log ((9:ℝ)/1000) + (7:ℝ) * Real.log 2 ≤ ((353748905684249:ℝ)/2500000000000000) := by
  have h := log_shift_bound ((9:ℝ)/1000) (-((19:ℝ)/125)) (7:ℤ) 20 (by norm_num) (by norm_num)
    (by norm_num [abs_of_neg])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_neg] at h1 h2
  constructor <;> linarith

lemma atom_L2a : (-((626800797711111:ℝ)/2500000000000000)) ≤ Real.log ((19:ℝ)/25000) + (10:ℝ) * Real.log 2 ∧
    Real.log ((19:ℝ)/25000) + (10:ℝ) * Real.log 2 ≤ (-((2507203190844441:ℝ)/10000000000000000)) := by
  have h := log_shift_bound ((19:ℝ)/25000) ((693:ℝ)/3125) (10:ℤ) 26 (by norm_num) (by norm_num)
    (by norm_num [abs_of_pos])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h1 h2
  constructor <;> linarith

lemma atom_Lm1 : (-((15211563719389:ℝ)/10000000000000000)) ≤ Real.log ((12481:ℝ)/25000) + (1:ℝ) * Real.log 2 ∧
    Real.log ((12481:ℝ)/25000) + (1:ℝ) * Real.log 2 ≤ (-((7605781859693:ℝ)/5000000000000000)) := by
  have h := log_shift_bound ((12481:ℝ)/25000) ((19:ℝ)/12500) (1:ℤ) 6 (by norm_num) (by norm_num)
    (by norm_num [abs_of_pos])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h1 h2
  constructor <;> linarith

lemma atom_Lc : ((532753288588603:ℝ)/10000000000000000) ≤ Real.log ((103:ℝ)/12500) + (7:ℝ) * Real.log 2 ∧
    Real.log ((103:ℝ)/12500) + (7:ℝ) * Real.log 2 ≤ ((266376644294303:ℝ)/5000000000000000) := by
  have h := log_shift_bound ((103:ℝ)/12500) (-((171:ℝ)/3125)) (7:ℤ) 13 (by norm_num) (by norm_num)
    (by norm_num [abs_of_neg])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_neg] at h1 h2
  constructor <;> linarith

lemma atom_Lm2 : (-((166173058234379:ℝ)/10000000000000000)) ≤ Real.log ((6147:ℝ)/12500) + (1:ℝ) * Real.log 2 ∧
    Real.log ((6147:ℝ)/12500) + (1:ℝ) * Real.log 2 ≤ (-((20771632279297:ℝ)/1250000000000000)) := by
  have h := log_shift_bound ((6147:ℝ)/12500) ((103:ℝ)/6250) (1:ℤ) 9 (by norm_num) (by norm_num)
    (by norm_num [abs_of_pos])
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h1 h2
  constructor <;> linarith

lemma kappa_id : kappa ((19:ℝ)/50000) ((991:ℝ)/1000) * Real.log 2 =
    -(991/1000 * Real.log (991/1000)) - 9/1000 * Real.log (9/1000) + Real.log 2
      + 19/25000 * Real.log (19/25000) + 12481/25000 * Real.log (12481/25000)
      + 103/12500 * Real.log (103/12500) + 6147/12500 * Real.log (6147/12500) := by
  norm_num [kappa, binEntropy, hgen, xlog2, Real.logb]
  rw [show Real.log (1/2) = - Real.log 2 by simp]
  field_simp
  ring

lemma e13 : Real.log (1/3) = -Real.log 3 := by simp
lemma e23 : Real.log (2/3) = Real.log 2 - Real.log 3 := by rw [Real.log_div] <;> norm_num
lemma e12 : Real.log (1/2) = -Real.log 2 := by simp

lemma kappa_gt : 4 * ((19:ℝ)/50000) < kappa ((19:ℝ)/50000) ((991:ℝ)/1000) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk := kappa_id
  have := atom_L2; have := atom_Lb; have := atom_L1b; have := atom_L2a; have := atom_Lm1
  have := atom_Lc; have := atom_Lm2
  refine lt_of_mul_lt_mul_right ?_ hl2.le
  linarith

lemma VR_le {μ θ : ℝ} (h1 : ((19:ℝ)/50000) ≤ μ) (h2 : μ ≤ 2 * ((19:ℝ)/50000)) (h3 : μ ≤ θ) (h4 : θ ≤ 2 * μ) :
    VR ((19:ℝ)/50000) ((991:ℝ)/1000) μ θ ≤ ((24637114294629:ℝ)/50000000000000) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have t1 := hgen_tangent (u := ((19:ℝ)/50000)) (v := μ - ((19:ℝ)/50000)) (p := 2/3) (q := 1/3)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have t2 := hgen_tangent (u := μ) (v := θ - μ) (p := 1/2) (q := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [e13, e23] at t1; rw [e12] at t2
  have := atom_L2; have := atom_L3
  refine le_of_mul_le_mul_right ?_ hl2
  unfold VR
  linarith

lemma VL_le {μ θ : ℝ} (h1 : ((19:ℝ)/50000) ≤ μ) (h2 : μ ≤ 2 * ((19:ℝ)/50000)) (h3 : μ ≤ θ) (h4 : θ ≤ 2 * μ) :
    VL ((19:ℝ)/50000) ((991:ℝ)/1000) μ θ ≤ ((2937783831:ℝ)/390625000000) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have t1 := hgen_tangent (u := 1 - ((991:ℝ)/1000)) (v := μ) (p := 19/225) (q := 206/225)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have t2 := hgen_tangent (u := 2 * μ) (v := θ) (p := 1/2) (q := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [e12] at t2
  have hk := kappa_id
  have := atom_L2; have := atom_Lr; have := atom_Lrq; have := atom_Lb; have := atom_L1b
  have := atom_L2a; have := atom_Lm1; have := atom_Lc; have := atom_Lm2
  have hE : 0 ≤ Real.log (206/225) - Real.log (19/225) - 2 * Real.log 2 := by linarith
  have hm := mul_nonneg (sub_nonneg.2 h2) hE
  refine le_of_mul_le_mul_right ?_ hl2
  unfold VL
  linarith

lemma VLR_le {μ θ : ℝ} (h1 : ((19:ℝ)/50000) ≤ μ) (h2 : μ ≤ 2 * ((19:ℝ)/50000)) (h3 : μ ≤ θ) (h4 : θ ≤ 2 * μ) :
    VL ((19:ℝ)/50000) ((991:ℝ)/1000) μ θ + VR ((19:ℝ)/50000) ((991:ℝ)/1000) μ θ ≤ 2 * ((49995826396691:ℝ)/200000000000000) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have t1 := hgen_tangent (u := 1 - ((991:ℝ)/1000)) (v := μ) (p := ((69694039:ℝ)/900000000)) (q := ((830305961:ℝ)/900000000))
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have t2 := hgen_tangent (u := 2 * μ) (v := θ) (p := 2/3) (q := 1/3)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have t3 := hgen_tangent (u := ((19:ℝ)/50000)) (v := μ - ((19:ℝ)/50000)) (p := ((31694039:ℝ)/38000000)) (q := ((6305961:ℝ)/38000000))
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have t4 := hgen_tangent (u := μ) (v := θ - μ) (p := 1/3) (q := 2/3)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [e13, e23] at t2 t4
  have hk := kappa_id
  have := atom_L2; have := atom_L3; have := atom_Lp1; have := atom_Lq1; have := atom_Lp3
  have := atom_Lq3; have := atom_Lb; have := atom_L1b
  have := atom_L2a; have := atom_Lm1; have := atom_Lc; have := atom_Lm2
  have hD : Real.log ((830305961:ℝ)/900000000) - Real.log ((69694039:ℝ)/900000000) + 3 * Real.log 3 + Real.log ((6305961:ℝ)/38000000)
      - Real.log ((31694039:ℝ)/38000000) - 6 * Real.log 2 ≤ ((2591:ℝ)/250000000000) := by linarith
  have hm := mul_le_mul_of_nonneg_left hD (by linarith : (0:ℝ) ≤ μ)
  refine le_of_mul_le_mul_right ?_ hl2
  unfold VL VR
  linarith

theorem section4_parameters :
    ∃ a b l r : ℝ, 0 < a ∧ 4 * a ≤ 1 - b ∧ 1 - b ≤ 1 / 2 ∧ 4 * a < kappa a b ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        min (volumeEnvelope a b t) (min t ((1 - t) / 2)) ≤ t * l + (1 - t) * r) ∧
      l + r < 1 / 2 - 1 / 25000 := by
  refine ⟨((19:ℝ)/50000), ((991:ℝ)/1000), ((90241241:ℝ)/12500000000), ((9854812753:ℝ)/20000000000), by norm_num, by norm_num, by norm_num, kappa_gt, ?_,
    by norm_num⟩
  rintro t ⟨ht0, ht1⟩
  have hne : (colorDomain ((19:ℝ)/50000)).Nonempty :=
    ⟨(((19:ℝ)/50000), ((19:ℝ)/50000)), ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  rcases le_or_gt t (1/2) with htt | htt
  · have hV : volumeEnvelope ((19:ℝ)/50000) ((991:ℝ)/1000) t ≤ (1 - 2 * t) * ((24637114294629:ℝ)/50000000000000) + 2 * t * ((49995826396691:ℝ)/200000000000000) := by
      apply csSup_le (hne.image _)
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hp
      have b0 := VR_le h1 h2 h3 h4
      have bh := VLR_le h1 h2 h3 h4
      have m1 := mul_le_mul_of_nonneg_left b0 (by linarith : (0:ℝ) ≤ 1 - 2 * t)
      have m2 := mul_le_mul_of_nonneg_left bh ht0
      dsimp only
      linarith
    rcases le_or_gt t ((331695428953:ℝ)/1000000000000) with h | h
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · exact (min_le_left _ _).trans (hV.trans (by linarith))
  · have hV : volumeEnvelope ((19:ℝ)/50000) ((991:ℝ)/1000) t ≤ (2 - 2 * t) * ((49995826396691:ℝ)/200000000000000) + (2 * t - 1) * ((2937783831:ℝ)/390625000000) := by
      apply csSup_le (hne.image _)
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hp
      have b1 := VL_le h1 h2 h3 h4
      have bh := VLR_le h1 h2 h3 h4
      have m1 := mul_le_mul_of_nonneg_left b1 (by linarith : (0:ℝ) ≤ 2 * t - 1)
      have m2 := mul_le_mul_of_nonneg_left bh (by linarith : (0:ℝ) ≤ 1 - t)
      dsimp only
      linarith
    rcases le_or_gt t ((160442729:ℝ)/320000000) with h | h
    · exact (min_le_left _ _).trans (hV.trans (by linarith))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

end SubsetSumPartialMatch.SubsetSum.NumS4

open SubsetSumPartialMatch.SubsetSum in
theorem solution :
    ∃ a b l r : ℝ, 0 < a ∧ 4 * a ≤ 1 - b ∧ 1 - b ≤ 1 / 2 ∧ 4 * a < kappa a b ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        min (volumeEnvelope a b t) (min t ((1 - t) / 2)) ≤ t * l + (1 - t) * r) ∧
      l + r < 1 / 2 - 1 / 25000 :=
  SubsetSumPartialMatch.SubsetSum.NumS4.section4_parameters

