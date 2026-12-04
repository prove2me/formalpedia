-- Prove2me | solution 1 for ImbalPricing.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:42:27.772235+00:00
-- url     : https://prove2.me/submissions/362e5e1a-2429-4ba9-9d4c-8afee4be5260

import Mathlib
import Definitions.hex_1c.hex_66.Def_ImbalPricing_Market
import Definitions.hex_73.hex_1c.Def_ImbalPricing_ExpectedDWL

open MeasureTheory ProbabilityTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (M : ImbalPricing.Market Ω N)
    (hM : M.Standing) (d : Fin N → ℝ) :
    M.expectedDWL d = (M.α₂ - M.α₁) / 2 * ∫ ω, (M.ε ω - M.L2 d ω) ^ 2 ∂M.μ ∧
      ((∑ i, M.γ i * covariance M.ε (M.ν i) M.μ = 0) →
        M.expectedDWL d =
            (M.α₂ - M.α₁) / 2 * (variance M.ε M.μ + ∫ ω, M.L2 d ω ^ 2 ∂M.μ) ∧
          M.expectedDWL d =
            (M.α₂ - M.α₁) / 2 *
              (∑ j, ∑ i, M.γ j * M.γ i * d j * d i + variance M.ε M.μ +
                ∑ j, ∑ i, M.γ j * M.γ i * covariance (M.ν j) (M.ν i) M.μ)) := by
  have hprob := hM.isProb
  -- pointwise closed form of the deadweight loss (Eq. (4))
  have hcost : ∀ a b h₁ h₂ : ℝ, ImbalPricing.hcgCost a b h₁ h₂
      = a * h₁ ^ 2 / 2 + a * h₁ * h₂ + b * h₂ ^ 2 / 2 := by
    intro a b h₁ h₂
    simp only [ImbalPricing.hcgCost]
    rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_add (f := fun _ => a * h₁) (g := fun h => b * (h - h₁))
      intervalIntegrable_const ((continuous_const.mul
        (continuous_id.sub continuous_const)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
    simp only [smul_eq_mul]
    ring
  have hDWL : ∀ ω, M.DWL d ω = (M.α₂ - M.α₁) / 2 * (M.ε ω - M.L2 d ω) ^ 2 := by
    intro ω
    simp only [ImbalPricing.Market.DWL, ImbalPricing.dwl, hcost, ImbalPricing.Market.H2]
    ring
  have h1 : M.expectedDWL d = (M.α₂ - M.α₁) / 2 * ∫ ω, (M.ε ω - M.L2 d ω) ^ 2 ∂M.μ := by
    simp only [ImbalPricing.Market.expectedDWL, hDWL, integral_const_mul]
  refine ⟨h1, fun hcov => ?_⟩
  -- second-moment bookkeeping
  set Y : Fin N → Ω → ℝ := fun i ω => M.γ i * (M.ν i ω - d i) with hY
  have hYm : ∀ i, MemLp (Y i) 2 M.μ := fun i =>
    ((hM.ν_memLp i).sub (memLp_const (d i))).const_mul (M.γ i)
  have hL2fun : M.L2 d = fun ω => ∑ i, Y i ω := by
    funext ω; rfl
  have hL2m : MemLp (M.L2 d) 2 M.μ := by
    have := memLp_finsetSum' Finset.univ (fun i _ => hYm i)
    rw [hL2fun]; convert this using 1; funext ω; simp
  have hεm := hM.ε_memLp
  have hprod : ∀ X Z : Ω → ℝ, MemLp X 2 M.μ → MemLp Z 2 M.μ →
      ∫ ω, X ω * Z ω ∂M.μ = covariance X Z M.μ + (∫ ω, X ω ∂M.μ) * ∫ ω, Z ω ∂M.μ := by
    intro X Z hX hZ
    rw [covariance_eq_sub hX hZ]; simp [Pi.mul_apply]
  have hintL2 : ∫ ω, M.L2 d ω ∂M.μ = -∑ i, M.γ i * d i := by
    rw [hL2fun, integral_finsetSum _ (fun i _ => (hYm i).integrable one_le_two)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hY]
    rw [integral_const_mul, integral_sub ((hM.ν_memLp i).integrable one_le_two)
      (integrable_const _), hM.ν_mean i]
    simp
  have hcovεL2 : covariance M.ε (M.L2 d) M.μ = ∑ i, M.γ i * covariance M.ε (M.ν i) M.μ := by
    rw [hL2fun, covariance_fun_sum_right hYm hεm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hY]
    rw [covariance_const_mul_right,
      covariance_sub_const_right ((hM.ν_memLp i).integrable one_le_two)]
  have hcovL2 : covariance (M.L2 d) (M.L2 d) M.μ
      = ∑ j, ∑ i, M.γ j * M.γ i * covariance (M.ν j) (M.ν i) M.μ := by
    rw [hL2fun, covariance_fun_sum_fun_sum hYm hYm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [hY]
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left ((hM.ν_memLp j).integrable one_le_two),
      covariance_sub_const_right ((hM.ν_memLp i).integrable one_le_two)]
    ring
  have hεε : ∫ ω, M.ε ω ^ 2 ∂M.μ = variance M.ε M.μ :=
    (variance_of_integral_eq_zero hεm.aemeasurable hM.ε_mean).symm
  have hεL2 : ∫ ω, M.ε ω * M.L2 d ω ∂M.μ = 0 := by
    rw [hprod _ _ hεm hL2m, hcovεL2, hcov, hM.ε_mean]; ring
  have hL2sq : ∫ ω, M.L2 d ω ^ 2 ∂M.μ
      = ∑ j, ∑ i, M.γ j * M.γ i * d j * d i
        + ∑ j, ∑ i, M.γ j * M.γ i * covariance (M.ν j) (M.ν i) M.μ := by
    simp_rw [sq]
    rw [hprod _ _ hL2m hL2m, hcovL2, hintL2, neg_mul_neg, Finset.sum_mul_sum]
    simp_rw [Finset.sum_comm (γ := Fin N) (f := fun j i => M.γ j * d j * (M.γ i * d i))]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hexp : ∫ ω, (M.ε ω - M.L2 d ω) ^ 2 ∂M.μ
      = ∫ ω, M.ε ω ^ 2 ∂M.μ - 2 * ∫ ω, M.ε ω * M.L2 d ω ∂M.μ + ∫ ω, M.L2 d ω ^ 2 ∂M.μ := by
    have iεε : Integrable (fun ω => M.ε ω ^ 2) M.μ := hεm.integrable_sq
    have iLL : Integrable (fun ω => M.L2 d ω ^ 2) M.μ := hL2m.integrable_sq
    have iεL : Integrable (fun ω => M.ε ω * M.L2 d ω) M.μ := hεm.integrable_mul hL2m
    have : (fun ω => (M.ε ω - M.L2 d ω) ^ 2)
        = fun ω => M.ε ω ^ 2 - 2 * (M.ε ω * M.L2 d ω) + M.L2 d ω ^ 2 := by
      funext ω; ring
    rw [this, integral_add (f := fun ω => M.ε ω ^ 2 - 2 * (M.ε ω * M.L2 d ω)) (iεε.sub (iεL.const_mul 2)) iLL, integral_sub (f := fun ω => M.ε ω ^ 2) iεε (iεL.const_mul 2),
      integral_const_mul]
  have h2 : M.expectedDWL d = (M.α₂ - M.α₁) / 2 * (variance M.ε M.μ + ∫ ω, M.L2 d ω ^ 2 ∂M.μ) := by
    rw [h1, hexp, hεε, hεL2]; ring
  refine ⟨h2, ?_⟩
  rw [h2, hL2sq]; ring
