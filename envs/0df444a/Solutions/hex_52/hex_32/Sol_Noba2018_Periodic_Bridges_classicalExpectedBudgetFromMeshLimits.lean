-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalExpectedBudgetFromMeshLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:16:29.133923+00:00
-- url     : https://prove2.me/submissions/8681c80c-b555-4249-afd2-53f4057ae8cd

import Theorems.hex_3b.hex_52.Thm_LoeffenRenaud2010_Bridges_real_dominated_path_budget_limits

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false


/-- Turn finite pathwise cash budgets with one vanishing last-cell excess
into the integrable expected terminal-and-cash budget at the stop. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T C D J : ℕ → Ω → ℝ) (term cash : Ω → ℝ)
    (w drift M B : ℝ) (hDrift : drift ≤ 0)
    (hTm : ∀ m, AEStronglyMeasurable (T m) P)
    (hCm : ∀ m, AEStronglyMeasurable (C m) P)
    (hJm : ∀ m, AEStronglyMeasurable (J m) P)
    (hTb : ∀ m, ∀ᵐ ω ∂P, ‖T m ω‖ ≤ M)
    (hCb : ∀ m, ∀ᵐ ω ∂P, ‖C m ω‖ ≤ B)
    (hJb : ∀ m, ∀ᵐ ω ∂P, ‖J m ω‖ ≤ B)
    (hTl : ∀ᵐ ω ∂P, Tendsto (fun m => T m ω) atTop (𝓝 (term ω)))
    (hCl : ∀ᵐ ω ∂P, Tendsto (fun m => C m ω) atTop (𝓝 (cash ω)))
    (hJl : ∀ᵐ ω ∂P, Tendsto (fun m => J m ω) atTop (𝓝 0))
    (hD : ∀ m, Integrable (D m) P)
    (hDl : Tendsto (fun m => ∫ ω, D m ω ∂P) atTop (𝓝 drift))
    (hRow : ∀ m, ∀ᵐ ω ∂P, T m ω + C m ω ≤ w + D m ω + J m ω) :
    Integrable term P ∧ Integrable cash P ∧
      (∫ ω, term ω + cash ω ∂P) ≤ w := by
  obtain ⟨hT,hTi,hTe⟩ := LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits
    P T term (fun _ => M) (integrable_const _) hTm hTb hTl
  obtain ⟨hC,hCi,hCe⟩ := LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits
    P C cash (fun _ => B) (integrable_const _) hCm hCb hCl
  obtain ⟨_,hJi,hJe⟩ := LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits
    P J (fun _ => 0) (fun _ => B) (integrable_const _) hJm hJb hJl
  have he (m : ℕ) : (∫ ω, T m ω ∂P) + (∫ ω, C m ω ∂P) ≤
      w + (∫ ω, D m ω ∂P) + (∫ ω, J m ω ∂P) := by
    have H := integral_mono_ae ((hTi m).add (hCi m))
      (((integrable_const w).add (hD m)).add (hJi m)) (hRow m)
    change (∫ ω, (T m + C m) ω ∂P) ≤
      (∫ ω, (((fun _ : Ω => w) + D m) + J m) ω ∂P) at H
    rw [integral_add' (hTi m) (hCi m),
      integral_add' ((integrable_const w).add (hD m)) (hJi m),
      integral_add' (integrable_const w) (hD m), integral_const,
      probReal_univ,one_smul] at H
    exact H
  have hLim := le_of_tendsto_of_tendsto' (hTe.add hCe)
    ((tendsto_const_nhds.add hDl).add hJe) he
  refine ⟨hT,hC,?_⟩
  rw [integral_add hT hC]
  simp only [integral_zero,add_zero] at hLim
  linarith


