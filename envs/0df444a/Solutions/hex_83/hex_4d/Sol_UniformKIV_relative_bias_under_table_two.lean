-- Prove2me | solution 1 for UniformKIV.relative_bias_under_table_two
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:39:14.48769+00:00
-- url     : https://prove2.me/submissions/6f3adbdc-4962-4559-984a-b79326e88e91
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f6.hex_51.Thm_UniformKIV_proposition_1
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open UniformKIV Filter Topology

private theorem bias_rate (n lam α ρ ε K : ℝ) (hn : 0 < n) (hl : 0 < lam) (hk : 0 ≤ K)
    (h : n ^ (1 + ε) ≤ K * lam ^ (-(ρ + 2*α))) :
    Real.sqrt n * lam ^ α / lam ^ (-ρ/2) ≤ Real.sqrt K * n ^ (-ε/2) := by
  have he : 0 < n ^ (ε/2) := Real.rpow_pos_of_pos hn _
  have hv : 0 < lam ^ (ρ/2) := Real.rpow_pos_of_pos hl _
  have hm : n ^ ((1+ε)/2) ≤ Real.sqrt K * lam ^ (-(ρ/2+α)) := by
    have hh := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_mul hk, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le,
      Real.sqrt_eq_rpow (lam ^ _), ← Real.rpow_mul hl.le,
      show (1+ε)*(1/2:ℝ)=(1+ε)/2 by ring,
      show -(ρ+2*α)*(1/2:ℝ)=-(ρ/2+α) by ring] at hh
  rw [show (1+ε)/2 = 1/2 + ε/2 by ring, Real.rpow_add hn, ← Real.sqrt_eq_rpow,
    Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl _),
    Real.rpow_add hl] at hm
  rw [neg_div, Real.rpow_neg hl.le, div_inv_eq_mul, neg_div, Real.rpow_neg hn.le,
    ← div_eq_mul_inv, le_div_iff₀ he]
  linarith only [hm]

private theorem bias_margin (μ : ℕ → ℝ) (ι β r p ε K : ℝ)
    (hi : 0 < ι) (hp : 0 < p) (hβ : ι/2 ≤ β) (hr : 0 ≤ r)
    (hε : 0 < ε) (hK : 0 < K) (hμ : ∀ n, 0 < μ n)
    (hwin : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1+ε) ≤ K * ((μ n)^ι)^(-p))
    (hstrict : ∀ᶠ n : ℕ in atTop, r * (μ n)^β < ((μ n)^ι)^((1:ℝ)/2)) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ᶠ n : ℕ in atTop, r * (μ n)^β ≤ δ * ((μ n)^ι)^((1:ℝ)/2) := by
  have identity (n : ℕ) : (μ n)^β = (μ n)^(β-ι/2) * ((μ n)^ι)^((1:ℝ)/2) := by
    rw [← Real.rpow_mul (hμ n).le, ← Real.rpow_add (hμ n)]
    congr 1
    ring
  by_cases h : β = ι/2
  · have hlt : r < 1 := by
      obtain ⟨n,hn⟩ := hstrict.exists
      rw [identity, h, sub_self, Real.rpow_zero, one_mul] at hn
      exact (mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hμ n) _) _)).1
        (show r * _ < 1 * _ by simpa using hn)
    refine ⟨r,hr,hlt,Eventually.of_forall fun n => ?_⟩
    rw [identity, h, sub_self, Real.rpow_zero, one_mul]
  have hlim : Tendsto μ atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      exact Eventually.of_forall fun n => hb.trans (hμ n)
    · intro b hb
      have hpow := (tendsto_rpow_atTop (show 0 < 1+ε by linarith)).comp
        tendsto_natCast_atTop_atTop
      filter_upwards [hwin, hpow.eventually_gt_atTop (K*(b^ι)^(-p))] with n hw hn
      by_contra! hn'
      have hpow' := Real.rpow_le_rpow hb.le hn' hi.le
      have hinv := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hb ι) hpow' (neg_nonpos.mpr hp.le)
      exact (not_lt_of_ge (hw.trans (mul_le_mul_of_nonneg_left hinv hK.le))) hn
  have hpos : 0 < β-ι/2 := by grind
  have hconv : Tendsto (fun n => r*(μ n)^(β-ι/2)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hpos.ne'] using
      (tendsto_const_nhds (x := r)).mul ((Real.continuous_rpow_const hpos.le).continuousAt.tendsto.comp hlim)
  refine ⟨1/2, by norm_num, by norm_num, ?_⟩
  filter_upwards [hconv.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with n hn
  rw [identity, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (Real.rpow_nonneg (hμ n).le _) _)


theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (ρ ι : ℝ) (hρ : 1 < ρ) (hi : 0 < ι) (hi' : ι ≤ 1)
    (μ lam : ℕ → ℝ) (hμ : ∀ n, 0 < μ n) (hμl : ∀ n, μ n ≤ lam n)
    (hl1 : ∀ n, lam n ≤ 1) (hreg : ∀ n, lam n = μ n ^ ι)
    (hstrict : ∀ᶠ n : ℕ in atTop, μ n ^ β * r < lam n ^ ((1:ℝ)/2))
    (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K)
    (hwin : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1+ε) ≤ K*lam n^(-(ρ+2*α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.sqrt n * ‖hml M (μ n) (lam n) - M.h0‖ / lam n ^ (-ρ/2) ≤ C * (n:ℝ)^(-ε/2) := by
  have hα := hA1.1
  have hβ := hA2.1
  have hβ1 := hA2.2.1
  have hr := hA2.2.2.1
  obtain ⟨δ, hδ0,hδ1,hm⟩ := bias_margin μ ι β r (ρ+2*α) ε K hi (by linarith)
    (by linarith) hr hε hK hμ (by simpa only [← hreg] using hwin)
    (by simpa only [← hreg, mul_comm r] using hstrict)
  let c := |specConst α| * ‖w0‖ / (1-δ)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by linarith)
  refine ⟨(c+1)*Real.sqrt K, by positivity, ?_⟩
  filter_upwards [hm,hstrict,hwin,eventually_ge_atTop (1:ℕ)] with n hmargin hstrictn hw hn
  have hl := lt_of_lt_of_le (hμ n) (hμl n)
  have hroot := Real.rpow_pos_of_pos hl ((1:ℝ)/2)
  rw [← hreg] at hmargin
  have hsc : specConst β ≤ 1 := by
    unfold specConst
    exact mul_le_one₀ (Real.rpow_le_one (by linarith) (by linarith) (by linarith))
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_one (by linarith) hβ1 (by linarith))
  have hfrac : specConst β * r * μ n ^ β / lam n ^ ((1:ℝ)/2) ≤ δ := by
    apply (div_le_iff₀ hroot).2
    calc
      _ = specConst β * (r * μ n ^ β) := by ring
      _ ≤ 1 * (r * μ n ^ β) := mul_le_mul_of_nonneg_right hsc (mul_nonneg hr (Real.rpow_nonneg (hμ n).le _))
      _ ≤ _ := by simpa using hmargin
  have hb := proposition_1 M κx κz σbar hM α w0 hA1 β r hA2 (μ n) (lam n)
    (hμ n) (hμl n) (hl1 n) hstrictn n
  have hb' := (le_div_iff₀ (by linarith : 0 < 1 - specConst β*r*μ n^β / lam n^((1:ℝ)/2))).1
    (hb.1.trans hb.2)
  have hnorm : Real.sqrt n * ‖hml M (μ n) (lam n) - M.h0‖ ≤ c * (Real.sqrt n * lam n^α) := by
    change _ ≤ _ / (1-δ) * _
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have hfirst := mul_le_mul_of_nonneg_left (sub_le_sub_left hfrac 1)
      (show 0 ≤ Real.sqrt n * ‖hml M (μ n) (lam n) - M.h0‖ by positivity)
    have hsecond := mul_le_mul_of_nonneg_right (le_abs_self (specConst α))
      (show 0 ≤ Real.sqrt n * lam n^α * ‖w0‖ by positivity)
    linarith only [hfirst, hb', hsecond]
  have hrate := bias_rate n (lam n) α ρ ε K (by exact_mod_cast (show 0 < n by omega)) hl hK.le hw
  calc
    _ ≤ (c * (Real.sqrt n * lam n^α)) / lam n^(-ρ/2) := div_le_div_of_nonneg_right hnorm (by positivity)
    _ = c * (Real.sqrt n * lam n^α / lam n^(-ρ/2)) := by ring
    _ ≤ c * (Real.sqrt K * (n:ℝ)^(-ε/2)) := mul_le_mul_of_nonneg_left hrate hc
    _ ≤ _ := by nlinarith [show 0 ≤ Real.sqrt K * (n:ℝ)^(-ε/2) by positivity]
