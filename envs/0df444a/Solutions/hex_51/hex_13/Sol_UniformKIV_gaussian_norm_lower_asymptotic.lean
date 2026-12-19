-- Prove2me | solution 1 for UniformKIV.gaussian_norm_lower_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:14:57.456323+00:00
-- url     : https://prove2.me/submissions/3d1277b2-2908-49c8-bb4f-c94cf1554cd6

import Theorems.hex_89.hex_76.Thm_UniformKIV_trace_lower_asymptotic
import Theorems.hex_c4.hex_49.Thm_UniformKIV_cov_op_upper_asymptotic
import Theorems.hex_a3.hex_fe.Thm_UniformKIV_gaussian_sq_norm_eq
import Theorems.hex_11.hex_17.Thm_UniformKIV_gaussian_norm_lower_tail
import Theorems.hex_72.hex_59.Thm_UniformKIV_U_bounded

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV

theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∀ ν : Measure Hx, IsGaussianWithCov ν (SigmaU M (μ n) (lam n)) →
        1 - η ≤ (ν {z | c * Real.sqrt (mtilde M (μ n) (lam n)) ≤ ‖z‖}).toReal := by
  obtain ⟨cA, hcA, hA⟩ := trace_lower_asymptotic M κx κz σbar σlow hM hNF α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias hTable2 hTable3
  obtain ⟨CB, hCB, hB⟩ := cov_op_upper_asymptotic M κx κz σbar σlow hM hNF α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias hTable2 hTable3
  obtain ⟨cm, hcm⟩ := hA3
  obtain ⟨c1, c2, hD⟩ := hD1
  obtain ⟨ε, hε, K, hK, hT⟩ := hTable2
  haveI : IsProbabilityMeasure M.P := hM.1
  have hα0 := hA1.1
  have hρx : 1 < ρx := hGx.1
  have hcm0 : 0 < cm := (hcm 0).1
  have hl0 : ∀ n, 0 < lam n := fun n => (hD n).2.2.1
  have hμ0 : ∀ n, 0 < μ n := fun n => (hD n).1
  have hrow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (1 + ε) * lam n ^ (ρx + 2 * α) ≤ K := by
    intro n hn
    have h := (hT n hn).1
    have hlp : 0 < lam n ^ (ρx + 2 * α) := Real.rpow_pos_of_pos (hl0 n) _
    rw [Real.rpow_neg (hl0 n).le] at h
    calc (n : ℝ) ^ (1 + ε) * lam n ^ (ρx + 2 * α)
        ≤ K * (lam n ^ (ρx + 2 * α))⁻¹ * lam n ^ (ρx + 2 * α) :=
          mul_le_mul_of_nonneg_right h hlp.le
      _ = K := by field_simp
  have hp0 : 0 < ρx + 2 * α := by linarith
  have hlam_tend : Tendsto lam atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => lam n ^ (ρx + 2 * α)) atTop (nhds 0) := by
      have hlim : Tendsto (fun n : ℕ => K * ((n : ℝ) ^ (-(1 + ε)))) atTop (nhds 0) := by
        have := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 + ε)).comp
          tendsto_natCast_atTop_atTop
        simpa using this.const_mul K
      refine squeeze_zero' (Eventually.of_forall fun n => (Real.rpow_pos_of_pos (hl0 n) _).le)
        ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h := hrow n hn
      have hnpos : (0 : ℝ) < (n : ℝ) ^ (1 + ε) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv, le_div_iff₀ hnpos]
      linarith
    have h2 := h1.rpow_const (p := 1 / (ρx + 2 * α)) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at h2
    refine h2.congr' (Eventually.of_forall fun n => ?_)
    rw [← Real.rpow_mul (hl0 n).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hpow_tend : Tendsto (fun n => lam n ^ (ρx - 1)) atTop (nhds 0) := by
    have := hlam_tend.rpow_const (p := ρx - 1) (Or.inr (by linarith))
    rwa [Real.zero_rpow (by linarith)] at this
  refine ⟨Real.sqrt cA / 2, by positivity, ?_⟩
  intro η hη
  by_cases hη1 : η < 1
  swap
  · refine Eventually.of_forall fun n ν hν => ?_
    have : 1 - η ≤ 0 := by linarith
    exact this.trans ENNReal.toReal_nonneg
  set k := 2 + Real.sqrt (2 * Real.log (1 / η)) with hk
  have hk0 : 0 < k := by positivity
  have hthr : 0 < cA * cm / (4 * (k ^ 2 * CB)) := by positivity
  filter_upwards [hA, hB, hpow_tend.eventually (gt_mem_nhds hthr)] with n hAn hBn hsmall
  intro ν hν
  haveI : IsProbabilityMeasure ν := hν.1
  obtain ⟨hUm, a, ha⟩ := U_bounded M κx κz σbar hM (μ n) (lam n) (hμ0 n) (hl0 n)
  have hint : Integrable (fun o => ‖U M (μ n) (lam n) o‖ ^ 2) M.P := by
    refine Integrable.of_bound (C := a ^ 2) (hUm.norm.pow 2) ?_
    filter_upwards [ha] with o ho
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) ho 2
  have h2 := gaussian_sq_norm_eq M.P (U M (μ n) (lam n)) hUm hint ν hν
  set mt := mtilde M (μ n) (lam n) with hmt
  have hl := hl0 n
  have hmt_lb : cm * lam n ^ (-ρx) ≤ mt := (hcm n).2
  have hmt0 : 0 < mt := lt_of_lt_of_le (by have := Real.rpow_pos_of_pos hl (-ρx); positivity) hmt_lb
  set s := Real.sqrt (CB / lam n) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = CB / lam n := Real.sq_sqrt (by positivity)
  have hC : ∀ h : Hx, ⟪h, SigmaU M (μ n) (lam n) h⟫_ℝ ≤ s ^ 2 * ‖h‖ ^ 2 := by
    intro h; rw [hs2]; exact hBn h
  have hτ : cA * mt ≤ ∫ z, ‖z‖ ^ 2 ∂ν := by rw [h2]; exact hAn
  have hV := gaussian_norm_lower_tail ν (SigmaU M (μ n) (lam n)) hν s (cA * mt) hs0 hC hτ η hη hη1
  -- the deterministic comparison
  have hkey : k ^ 2 * (CB / lam n) ≤ cA / 4 * mt := by
    have e1 : CB / lam n = CB * lam n ^ (ρx - 1) * lam n ^ (-ρx) := by
      rw [mul_assoc, ← Real.rpow_add hl]
      have : ρx - 1 + -ρx = -1 := by ring
      rw [this, Real.rpow_neg_one, div_eq_mul_inv]
    rw [e1]
    have hlr : 0 < lam n ^ (-ρx) := Real.rpow_pos_of_pos hl _
    have h3 : k ^ 2 * (CB * lam n ^ (ρx - 1)) ≤ cA * cm / 4 := by
      have := hsmall
      rw [lt_div_iff₀ (by positivity)] at this
      nlinarith
    calc k ^ 2 * (CB * lam n ^ (ρx - 1) * lam n ^ (-ρx))
        = k ^ 2 * (CB * lam n ^ (ρx - 1)) * lam n ^ (-ρx) := by ring
      _ ≤ cA * cm / 4 * lam n ^ (-ρx) := mul_le_mul_of_nonneg_right h3 hlr.le
      _ = cA / 4 * (cm * lam n ^ (-ρx)) := by ring
      _ ≤ cA / 4 * mt := mul_le_mul_of_nonneg_left hmt_lb (by positivity)
  have hks : k * s ≤ Real.sqrt cA / 2 * Real.sqrt mt := by
    have e1 : k * s = Real.sqrt (k ^ 2 * (CB / lam n)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hk0.le]
    have e2 : Real.sqrt cA / 2 * Real.sqrt mt = Real.sqrt (cA / 4 * mt) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
      have : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
    rw [e1, e2]; exact Real.sqrt_le_sqrt hkey
  have hsq : Real.sqrt (cA * mt) = Real.sqrt cA * Real.sqrt mt := Real.sqrt_mul hcA.le _
  have hsub : {z : Hx | Real.sqrt (cA * mt) - k * s ≤ ‖z‖} ⊆
      {z : Hx | Real.sqrt cA / 2 * Real.sqrt mt ≤ ‖z‖} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    rw [hsq] at hz
    linarith
  exact hV.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
