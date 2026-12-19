-- Prove2me | solution 1 for UniformKIV.bias_negligible_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:05:36.052239+00:00
-- url     : https://prove2.me/submissions/d3e47864-9c31-4a49-9a61-131fe278e162

import Theorems.hex_35.hex_61.Thm_UniformKIV_proposition_1_v2
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV

namespace UniformKIV.BN

lemma specConst_nonneg {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) : 0 ≤ specConst ν := by
  unfold specConst
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg h0 _)

lemma specConst_le_one {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) : specConst ν ≤ 1 := by
  unfold specConst
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - ν) (w₂ := ν) (p₁ := 1 - ν) (p₂ := ν)
    (by linarith) h0 (by linarith) h0 (by ring)
  nlinarith

/-- Square root of the first Table 2 row: `n^{1+ε} λ^{ρx+2α} ≤ K` gives
`√n λ^α ≤ √K n^{-ε/2} λ^{-ρx/2}`. -/
lemma key_scalar {N l ε α ρx K : ℝ} (hN : 0 < N) (hl : 0 < l)
    (h : N ^ (1 + ε) * l ^ (ρx + 2 * α) ≤ K) :
    Real.sqrt N * l ^ α ≤ Real.sqrt K * N ^ (-(ε / 2)) * l ^ (-(ρx / 2)) := by
  have h1 : Real.sqrt (N ^ (1 + ε) * l ^ (ρx + 2 * α)) ≤ Real.sqrt K := Real.sqrt_le_sqrt h
  have h2 : Real.sqrt (N ^ (1 + ε) * l ^ (ρx + 2 * α)) =
      N ^ ((1 + ε) / 2) * l ^ ((ρx + 2 * α) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN.le,
      ← Real.rpow_mul hl.le]
    ring_nf
  have h3 : Real.sqrt N * l ^ α = N ^ ((1 + ε) / 2) * l ^ ((ρx + 2 * α) / 2) *
      (N ^ (-(ε / 2)) * l ^ (-(ρx / 2))) := by
    rw [Real.sqrt_eq_rpow]
    have e1 : N ^ ((1 + ε) / 2) * N ^ (-(ε / 2)) = N ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hN]; ring_nf
    have e2 : l ^ ((ρx + 2 * α) / 2) * l ^ (-(ρx / 2)) = l ^ α := by
      rw [← Real.rpow_add hl]; ring_nf
    calc N ^ ((1 : ℝ) / 2) * l ^ α = (N ^ ((1 + ε) / 2) * N ^ (-(ε / 2))) *
          (l ^ ((ρx + 2 * α) / 2) * l ^ (-(ρx / 2))) := by rw [e1, e2]
      _ = _ := by ring
  rw [h3, ← h2]
  have : 0 ≤ N ^ (-(ε / 2)) * l ^ (-(ρx / 2)) := by positivity
  calc _ ≤ Real.sqrt K * (N ^ (-(ε / 2)) * l ^ (-(ρx / 2))) := mul_le_mul_of_nonneg_right h1 this
    _ = _ := by ring

/-- Square root of Assumption 3: `c_m λ^{-ρx} ≤ m̃` gives `√c_m λ^{-ρx/2} ≤ √m̃`. -/
lemma sqrt_inst {cm l ρx mt : ℝ} (hcm : 0 < cm) (hl : 0 < l) (h : cm * l ^ (-ρx) ≤ mt) :
    Real.sqrt cm * l ^ (-(ρx / 2)) ≤ Real.sqrt mt := by
  have h1 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hcm.le] at h1
  have : Real.sqrt (l ^ (-ρx)) = l ^ (-(ρx / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le]; ring_nf
  rwa [this] at h1

end UniformKIV.BN

open UniformKIV.BN in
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
    ∃ (a K : ℝ), 0 < a ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      Real.sqrt n * ‖hml M (μ n) (lam n) - M.h0‖ ≤ K * (n : ℝ) ^ (-a) * Real.sqrt (mtilde M (μ n) (lam n)) := by
  obtain ⟨cm, hcm⟩ := hA3
  obtain ⟨c1, c2, hD⟩ := hD1
  obtain ⟨N0, hN0⟩ := hbias
  obtain ⟨ε, hε, K, hK, hT⟩ := hTable2
  have hα0 := hA1.1
  have hα1 := hA1.2.1
  have hβ0 := hA2.1
  have hβ1 := hA2.2.1
  have hr0 := hA2.2.2.1
  have hρx : 1 < ρx := hGx.1
  have hcm0 : 0 < cm := (hcm 0).1
  have hμ0 : ∀ n, 0 < μ n := fun n => (hD n).1
  have hμ1 : ∀ n, μ n < 1 := fun n => (hD n).2.1
  have hl0 : ∀ n, 0 < lam n := fun n => (hD n).2.2.1
  have hl1 : ∀ n, lam n < 1 := fun n => (hD n).2.2.2.1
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
  set s := β / ι - 1 / 2 with hs
  have hs0 : 0 ≤ s := by
    have : β ≤ β / ι := by rw [le_div_iff₀ hι0]; nlinarith
    linarith
  have hratio : ∀ n, μ n ^ β / lam n ^ ((1 : ℝ) / 2) = lam n ^ s := by
    intro n
    have : μ n ^ β = lam n ^ (β / ι) := by
      rw [hregime n, ← Real.rpow_mul (hμ0 n).le]; congr 1; field_simp
    rw [this, ← Real.rpow_sub (hl0 n)]
  have hsc0 := specConst_nonneg (by linarith : (0 : ℝ) ≤ β) hβ1
  have hsc1 := specConst_le_one (by linarith : (0 : ℝ) ≤ β) hβ1
  obtain ⟨c, hc1, hcev⟩ : ∃ c < 1, ∀ᶠ n : ℕ in atTop,
      specConst β * r * μ n ^ β / lam n ^ ((1 : ℝ) / 2) ≤ c := by
    rcases hs0.lt_or_eq with hpos | hzero
    · refine ⟨1 / 2, by norm_num, ?_⟩
      have ht : Tendsto (fun n => specConst β * r * lam n ^ s) atTop (nhds 0) := by
        have := hlam_tend.rpow_const (p := s) (Or.inr hs0)
        rw [Real.zero_rpow hpos.ne'] at this
        simpa using this.const_mul (specConst β * r)
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
      rw [mul_div_assoc, hratio]; exact hn.le
    · refine ⟨r, ?_, Eventually.of_forall fun n => ?_⟩
      · have h := hN0 N0 le_rfl
        have e := hratio N0
        rw [← hzero, Real.rpow_zero,
          div_eq_one_iff_eq (Real.rpow_pos_of_pos (hl0 N0) _).ne'] at e
        rw [e] at h
        have := Real.rpow_pos_of_pos (hl0 N0) ((1 : ℝ) / 2)
        nlinarith
      · rw [mul_div_assoc, hratio, ← hzero, Real.rpow_zero, mul_one]
        nlinarith
  refine ⟨ε / 2, Real.sqrt K * ‖w0‖ / ((1 - c) * Real.sqrt cm) + 1, by positivity, ?_, ?_⟩
  · have : 0 < 1 - c := by linarith
    positivity
  filter_upwards [hcev, eventually_ge_atTop (max N0 1)] with n hcn hn
  have hn0 : N0 ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hNpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hμl : μ n ≤ lam n := by
    rw [hregime n]
    have := Real.rpow_le_rpow_of_exponent_ge (hμ0 n) (hμ1 n).le hι1
    simpa using this
  obtain ⟨h1, h2⟩ := proposition_1_v2 M κx κz σbar hM α w0 hA1 β r hA2 hWS (μ n) (lam n)
    (hμ0 n) hμl (hl1 n).le (hN0 n hn0) n
  set x := specConst β * r * μ n ^ β / lam n ^ ((1 : ℝ) / 2) with hx
  have hden : 0 < 1 - c := by linarith
  have hden' : 1 - c ≤ 1 - x := by linarith
  have hlα : 0 ≤ lam n ^ α := (Real.rpow_pos_of_pos (hl0 n) _).le
  have hA := key_scalar hNpos (hl0 n) (hrow n hn1)
  have hB := sqrt_inst hcm0 (hl0 n) (hcm n).2
  set mt := mtilde M (μ n) (lam n)
  have hsα := specConst_le_one hα0 hα1
  have hsα0 := specConst_nonneg hα0 hα1
  have hsqn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hnum : Real.sqrt n * (specConst α * lam n ^ α * ‖w0‖) ≤ Real.sqrt n * lam n ^ α * ‖w0‖ := by
    have : specConst α * (lam n ^ α * ‖w0‖) ≤ 1 * (lam n ^ α * ‖w0‖) :=
      mul_le_mul_of_nonneg_right hsα (mul_nonneg hlα (norm_nonneg w0))
    calc Real.sqrt n * (specConst α * lam n ^ α * ‖w0‖)
        = Real.sqrt n * (specConst α * (lam n ^ α * ‖w0‖)) := by ring
      _ ≤ Real.sqrt n * (1 * (lam n ^ α * ‖w0‖)) := mul_le_mul_of_nonneg_left this hsqn
      _ = _ := by ring
  have step1 : Real.sqrt n * ‖hml M (μ n) (lam n) - M.h0‖ ≤
      Real.sqrt n * lam n ^ α * ‖w0‖ / (1 - c) := by
    refine (h1.trans h2).trans ?_
    calc Real.sqrt n * (specConst α * lam n ^ α * ‖w0‖) / (1 - x)
        ≤ Real.sqrt n * lam n ^ α * ‖w0‖ / (1 - x) := by
          exact div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ Real.sqrt n * lam n ^ α * ‖w0‖ / (1 - c) := by
          exact div_le_div_of_nonneg_left (by positivity) hden hden'
  have hsc : 0 < Real.sqrt cm := Real.sqrt_pos.2 hcm0
  have hE : 0 < (n : ℝ) ^ (-(ε / 2)) := Real.rpow_pos_of_pos hNpos _
  have hB' : lam n ^ (-(ρx / 2)) ≤ Real.sqrt mt / Real.sqrt cm := by
    rw [le_div_iff₀ hsc, mul_comm]; exact hB
  refine step1.trans ?_
  have hw : 0 ≤ ‖w0‖ := norm_nonneg w0
  calc Real.sqrt n * lam n ^ α * ‖w0‖ / (1 - c)
      ≤ (Real.sqrt K * (n : ℝ) ^ (-(ε / 2)) * lam n ^ (-(ρx / 2))) * ‖w0‖ / (1 - c) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul_of_nonneg_right hA hw
    _ ≤ (Real.sqrt K * (n : ℝ) ^ (-(ε / 2)) * (Real.sqrt mt / Real.sqrt cm)) * ‖w0‖ / (1 - c) := by
        apply div_le_div_of_nonneg_right _ hden.le
        apply mul_le_mul_of_nonneg_right _ hw
        exact mul_le_mul_of_nonneg_left hB' (by positivity)
    _ = (Real.sqrt K * ‖w0‖ / ((1 - c) * Real.sqrt cm)) * (n : ℝ) ^ (-(ε / 2)) *
          Real.sqrt mt := by
        field_simp
    _ ≤ (Real.sqrt K * ‖w0‖ / ((1 - c) * Real.sqrt cm) + 1) * (n : ℝ) ^ (-(ε / 2)) *
          Real.sqrt mt := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        apply mul_le_mul_of_nonneg_right _ hE.le
        linarith
