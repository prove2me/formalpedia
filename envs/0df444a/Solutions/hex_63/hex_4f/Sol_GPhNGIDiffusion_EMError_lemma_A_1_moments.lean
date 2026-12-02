-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.lemma_A_1_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:04:03.298898+00:00
-- url     : https://prove2.me/submissions/3cec8b45-b446-4189-a8ad-69e746c8353f

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_8b.hex_fa.Def_GPhNGIDiffusion_EMError_Distances
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_3e.hex_4c.Def_GPhNGIDiffusion_EMError_EulerMaruyama
import Definitions.hex_08.hex_b5.Def_GPhNGIDiffusion_EMError_Lyapunov
import Theorems.hex_eb.hex_ee.Thm_GPhNGIDiffusion_EMError_lemma_A_1_generator
import Theorems.hex_8f.hex_f5.Thm_GPhNGIDiffusion_OccupationCLT_lyapunov_moment_bound
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Theorems.hex_b7.hex_09.Thm_EthierKurtz_exists_isStandardBrownian
import Theorems.hex_49.hex_93.Thm_GPhNGIDiffusion_EMError_additiveSDE_flow_exists

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace A1M
open GPhNGIDiffusion

variable {d : ℕ}

/-- The same model, as a structure of the `OccupationCLT` library. -/
noncomputable def toOcc (M : EMError.Model d) : OccupationCLT.Model d where
  α := M.α
  β := M.β
  p := M.p
  v := M.v
  P := M.P
  σ := M.σ
  α_pos := M.hα
  p_nonneg := M.hp_nonneg
  p_sum := M.hp_sum
  v_pos := M.hv
  P_nonneg := M.hP_nonneg
  P_rowSum := M.hP_rowsum
  P_diag := M.hP_diag
  P_inv := (Matrix.isUnit_iff_isUnit_det _).2 M.hP_inv
  mean_one := M.hζ
  elliptic := M.hell

lemma g_eq (M : EMError.Model d) : (toOcc M).g = M.drift := by
  funext y
  ext i
  simp [OccupationCLT.Model.g, EMError.Model.drift, toOcc, OccupationCLT.Model.R,
    EMError.Model.R, OccupationCLT.Model.pE, OccupationCLT.eDot, Matrix.ofLp_toEuclideanCLM,
    max_comm, Matrix.sub_mulVec, Matrix.sub_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma gen_eq (M : EMError.Model d) (W : EthierKurtz.SDEState d → ℝ) (y : EthierKurtz.SDEState d) :
    (toOcc M).gen W y = EMError.generator M.drift M.σ W y := by
  unfold OccupationCLT.Model.gen EMError.generator EMError.partial2
  rw [g_eq]
  simp only [gradient, InnerProductSpace.toDual_symm_apply, iteratedFDeriv_two_apply]
  congr 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [toOcc]
  ring

lemma one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : (1 + t) ^ n ≤ 2 ^ n * (1 + t ^ n) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ 2 ^ n * (1 + t ^ n) := by
        have : (0 : ℝ) ≤ t ^ n := by positivity
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
  · calc (1 + t) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2 ^ n * t ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (1 + t ^ n) := by
        have : (0 : ℝ) ≤ 2 ^ n := by positivity
        nlinarith

/-- (A.8) for the transition function, from the Lyapunov moment bound along an explicit solution. -/
lemma A8 (M : EMError.Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : EMError.IsTransitionFunction M.drift M.σ P)
    (V : EthierKurtz.SDEState d → ℝ) (c₁ c₁' : ℝ) (hV : EMError.IsLyapunovFn M V c₁ c₁')
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (cℓ : ℝ) (hcℓ : 0 < cℓ)
    (hgen : ∀ x, EMError.generator M.drift M.σ (fun y => V y ^ ℓ) x ≤ -c₁ * V x ^ ℓ + cℓ)
    (x : EthierKurtz.SDEState d) (t : ℝ≥0) :
    IsProbabilityMeasure (P t x) ∧
      ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂(P t x) ≤
        ENNReal.ofReal (Real.exp (-c₁ * t) * V x ^ ℓ + cℓ * (1 - Real.exp (-c₁ * t)) / c₁) := by
  obtain ⟨Ω, mΩ, Pr, hPr, B, hB⟩ := EthierKurtz.exists_isStandardBrownian d
  have hlip := (OccupationCLT.drift_lipschitz (toOcc M)).1
  rw [g_eq] at hlip
  obtain ⟨X, hX⟩ := EMError.additiveSDE_flow_exists M.drift _ hlip M.σ B hB.2.1
  have hsol : OccupationCLT.IsSolution M.drift M.σ B X :=
    fun x ω => ⟨(hX x).1 ω, fun t => (hX x).2 ω t⟩
  have hsol' : OccupationCLT.IsSolution (toOcc M).g (toOcc M).σ B X := by
    rw [g_eq]; exact hsol
  have hdiff : OccupationCLT.IsDiffusion (toOcc M) Pr B X := ⟨hPr, hB, hsol'⟩
  have hmeas : Measurable (X x t) :=
    (OccupationCLT.solution_adapted M.drift _ hlip M.σ B hB.1 X hsol x).2.1 t
  have hlaw : Pr.map (X x t) = P t x := hP Ω Pr B (X x) x hB (hX x) t
  obtain ⟨hC2, hV0, ⟨a, A, Bc, ha, hA, hBc, hab⟩, -, hc₁, -, -⟩ := hV
  have hcoer : ∀ R : ℝ, ∃ r : ℝ, ∀ y, V y ^ ℓ ≤ R → ‖y‖ ≤ r := by
    intro R
    refine ⟨Real.sqrt (max 1 R / a), fun y hy => ?_⟩
    have hVle : V y ≤ max 1 R := by
      by_cases h1 : V y ≤ 1
      · exact le_max_of_le_left h1
      · push Not at h1
        exact le_max_of_le_right ((le_self_pow₀ h1.le (by omega)).trans hy)
    have h2 : ‖y‖ ^ 2 ≤ max 1 R / a := by
      rw [le_div_iff₀ ha]; nlinarith [(hab y).1]
    have := Real.abs_le_sqrt h2
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have hpoly : ∀ y, V y ^ ℓ ≤ ((A + Bc) ^ ℓ * 2 ^ ℓ) * (1 + ‖y‖ ^ (2 * ℓ)) := by
    intro y
    have h1 : V y ≤ (A + Bc) * (1 + ‖y‖ ^ 2) := by
      have := (hab y).2
      have : 0 ≤ ‖y‖ ^ 2 := by positivity
      nlinarith
    calc V y ^ ℓ ≤ ((A + Bc) * (1 + ‖y‖ ^ 2)) ^ ℓ := pow_le_pow_left₀ (hV0 y) h1 ℓ
      _ = (A + Bc) ^ ℓ * (1 + ‖y‖ ^ 2) ^ ℓ := mul_pow _ _ _
      _ ≤ (A + Bc) ^ ℓ * (2 ^ ℓ * (1 + (‖y‖ ^ 2) ^ ℓ)) := by
          gcongr; exact one_add_pow_le _ (by positivity) ℓ
      _ = ((A + Bc) ^ ℓ * 2 ^ ℓ) * (1 + ‖y‖ ^ (2 * ℓ)) := by rw [← pow_mul]; ring
  have hgen' : ∀ y, (toOcc M).gen (fun y => V y ^ ℓ) y ≤ -c₁ * V y ^ ℓ + cℓ := fun y => by
    rw [gen_eq]; exact hgen y
  have hmb := OccupationCLT.lyapunov_moment_bound (toOcc M) Pr B X hdiff (fun y => V y ^ ℓ)
    (hC2.pow ℓ) (fun y => pow_nonneg (hV0 y) ℓ) hcoer (2 * ℓ) (by omega) _ hpoly c₁ cℓ hc₁
    hcℓ.le hgen' x t
  have hFm : Measurable fun y => ENNReal.ofReal (V y ^ ℓ) :=
    ENNReal.measurable_ofReal.comp (hC2.continuous.pow ℓ).measurable
  refine ⟨hlaw ▸ Measure.isProbabilityMeasure_map hmeas.aemeasurable, ?_⟩
  rw [← hlaw, lintegral_map hFm hmeas,
    ← ofReal_integral_eq_lintegral_ofReal hmb.1 (ae_of_all _ fun ω => pow_nonneg (hV0 _) ℓ)]
  exact ENNReal.ofReal_le_ofReal (hmb.2.trans_eq (by ring))

end A1M

open GPhNGIDiffusion.EMError in
theorem solution {d : ℕ} (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P)
    (μ : Measure (EthierKurtz.SDEState d)) (hμ : IsInvariantMeasure P μ)
    (V : EthierKurtz.SDEState d → ℝ) (c₁ c₁' : ℝ) (hV : IsLyapunovFn M V c₁ c₁')
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ cℓ : ℝ, 0 < cℓ ∧
      (∀ x, generator M.drift M.σ (fun y => V y ^ ℓ) x ≤ -c₁ * V x ^ ℓ + cℓ) ∧
      (∀ (x : EthierKurtz.SDEState d) (t : ℝ≥0),
        ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂(P t x) ≤
          ENNReal.ofReal (Real.exp (-c₁ * t) * V x ^ ℓ + cℓ * (1 - Real.exp (-c₁ * t)) / c₁)) ∧
      ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂μ ≤ ENNReal.ofReal (cℓ / c₁) ∧
      ∃ C : ℝ, ∫⁻ y, ‖y‖ₑ ^ (2 * ℓ) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨cℓ, hcℓ, hgen⟩ := lemma_A_1_generator M V c₁ c₁' hV ℓ hℓ
  have hA8 := A1M.A8 M P hP V c₁ c₁' hV ℓ hℓ cℓ hcℓ hgen
  obtain ⟨hC2, hV0, ⟨a, A, Bc, ha, hA, hBc, hab⟩, -, hc₁, -, -⟩ := hV
  have := hμ.1
  set F : EthierKurtz.SDEState d → ℝ≥0∞ := fun y => ENNReal.ofReal (V y ^ ℓ) with hFdef
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (hC2.continuous.pow ℓ).measurable
  -- the bound at time `n` along the invariant measure, truncated at level `N`
  set G : ℕ → ℕ → EthierKurtz.SDEState d → ℝ≥0∞ := fun N n y =>
    min (ENNReal.ofReal (Real.exp (-c₁ * (n : ℝ≥0)) * V y ^ ℓ +
      cℓ * (1 - Real.exp (-c₁ * (n : ℝ≥0))) / c₁)) N with hGdef
  have hle : ∀ N n : ℕ, ∫⁻ y, min (F y) N ∂μ ≤ ∫⁻ y, G N n y ∂μ := by
    intro N n
    have e : ∫⁻ y, min (F y) N ∂μ = ∫⁻ y, min (F y) N ∂(dualAction P (n : ℝ≥0) μ) := by
      rw [hμ.2]
    rw [e]
    refine (Measure.lintegral_bind_le _ _ _).trans (lintegral_mono fun x => ?_)
    obtain ⟨hprob, hb⟩ := hA8 x n
    refine le_min ((lintegral_mono fun y => min_le_left _ _).trans hb) ?_
    calc ∫⁻ y, min (F y) N ∂(P n x) ≤ ∫⁻ _, (N : ℝ≥0∞) ∂(P n x) :=
          lintegral_mono fun y => min_le_right _ _
      _ = N := by simp
  have hexp : Tendsto (fun n : ℕ => Real.exp (-c₁ * ((n : ℝ≥0) : ℝ))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have : Tendsto (fun n : ℕ => ((n : ℝ≥0) : ℝ)) atTop atTop := by
      simpa using tendsto_natCast_atTop_atTop
    exact this.const_mul_atTop_of_neg (by linarith)
  have hlim : ∀ N : ℕ, Tendsto (fun n => ∫⁻ y, G N n y ∂μ) atTop
      (𝓝 (∫⁻ _, min (ENNReal.ofReal (cℓ / c₁)) (N : ℝ≥0∞) ∂μ)) := by
    intro N
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (N : ℝ≥0∞)) (fun n => ?_)
      (fun n => ae_of_all _ fun y => min_le_right _ _) (by simp) (ae_of_all _ fun y => ?_)
    · exact (ENNReal.measurable_ofReal.comp ((measurable_const.mul
        (hC2.continuous.pow ℓ).measurable).add measurable_const)).min measurable_const
    · have h1 : Tendsto (fun n : ℕ => Real.exp (-c₁ * ((n : ℝ≥0) : ℝ)) * V y ^ ℓ +
          cℓ * (1 - Real.exp (-c₁ * ((n : ℝ≥0) : ℝ))) / c₁) atTop
          (𝓝 (0 * V y ^ ℓ + cℓ * (1 - 0) / c₁)) :=
        (hexp.mul_const _).add (((tendsto_const_nhds.sub hexp).const_mul cℓ).div_const c₁)
      rw [zero_mul, zero_add, sub_zero, mul_one] at h1
      exact ((ENNReal.continuous_ofReal.tendsto _).comp h1).min tendsto_const_nhds
  have hN : ∀ N : ℕ, ∫⁻ y, min (F y) N ∂μ ≤ ENNReal.ofReal (cℓ / c₁) := by
    intro N
    have := ge_of_tendsto' (hlim N) (hle N)
    refine this.trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact min_le_left _ _
  have hμV : ∫⁻ y, F y ∂μ ≤ ENNReal.ofReal (cℓ / c₁) := by
    have e : ∀ y, F y = ⨆ N : ℕ, min (F y) N := by
      intro y
      refine le_antisymm ?_ (iSup_le fun N => min_le_left _ _)
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (show F y ≠ ∞ from ENNReal.ofReal_ne_top)
      exact le_iSup_of_le N (le_of_eq (min_eq_left hN.le).symm)
    calc ∫⁻ y, F y ∂μ = ∫⁻ y, ⨆ N : ℕ, min (F y) N ∂μ := lintegral_congr fun y => e y
      _ = ⨆ N : ℕ, ∫⁻ y, min (F y) N ∂μ :=
          lintegral_iSup (fun N => hFm.min measurable_const)
            (fun N N' h y => min_le_min_left _ (by exact_mod_cast h))
      _ ≤ _ := iSup_le hN
  refine ⟨cℓ, hcℓ, hgen, fun x t => (hA8 x t).2, hμV, (a⁻¹) ^ ℓ * (cℓ / c₁), ?_⟩
  have hpt : ∀ y, ‖y‖ₑ ^ (2 * ℓ) ≤ ENNReal.ofReal ((a⁻¹) ^ ℓ) * F y := by
    intro y
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hFdef,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ ℓ
    rw [inv_mul_eq_div, le_div_iff₀ ha]
    nlinarith [(hab y).1]
  calc ∫⁻ y, ‖y‖ₑ ^ (2 * ℓ) ∂μ ≤ ∫⁻ y, ENNReal.ofReal ((a⁻¹) ^ ℓ) * F y ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal ((a⁻¹) ^ ℓ) * ∫⁻ y, F y ∂μ := lintegral_const_mul _ hFm
    _ ≤ ENNReal.ofReal ((a⁻¹) ^ ℓ) * ENNReal.ofReal (cℓ / c₁) := by gcongr
    _ = ENNReal.ofReal ((a⁻¹) ^ ℓ * (cℓ / c₁)) := (ENNReal.ofReal_mul (by positivity)).symm
