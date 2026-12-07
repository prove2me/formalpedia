-- Prove2me | solution 1 for ComplementarySourcing.Supplement.theorem_a2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:34:43.201209+00:00
-- url     : https://prove2.me/submissions/10d1d49f-836b-48a1-b1ab-1226046649e8

import Mathlib
import Definitions.hex_99.hex_5c.Def_ComplementarySourcing_StackelbergGame_IsEquilibrium
import Definitions.hex_67.hex_f5.Def_ComplementarySourcing_ModelM_game
import Definitions.hex_b2.hex_6d.Def_ComplementarySourcing_ModelM_supplierProfit
import Definitions.hex_89.hex_1b.Def_ComplementarySourcing_ModelS_game
import Definitions.hex_89.hex_9f.Def_ComplementarySourcing_ModelS_manufacturerProfit

namespace ComplementarySourcing.Supplement

/-- **Theorem A2** (constant market risk, endogenous wholesale price). Suppose the market appetite
is known and constant, `ϵ ≡ ϵ₀`, and `rµ ≥ 2ϵ₀`. The first-mover disadvantage is reversed for
both the manufacturer and the supplier: `π^{M∗}_m > π^{S∗}_m` and `π^{S∗}_s > π^{M∗}_s`.
Wang, Yin, Chen, Webster, *Investment Efforts Under Complementary Sourcing*, SSRN 3592730
(PDF of March 1, 2022), §A3, p.A15 (PDF 43), and Theorem A2, p.A19 (PDF 47).

**Formalization Note.** The constant-risk models are the mission's Bernoulli Models (M) and (S)
at `σ = 0` (both realizations equal `ϵ₀`, the page's "special case of the Bernoulli distribution
when σ = 0", p.18). The conclusion holds for every equilibrium of each model. `0 < ϵ₀` is the
reading of a market appetite: at `ϵ₀ = 0` every profit is `0`. -/
theorem theorem_a2_p2o_stage3 {μ α r ε₀ xM wM xS wS : ℝ} {sM sS : ℝ × ℝ → ℝ → ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α) (hε₀ : 0 < ε₀) (hr : r * μ ≥ 2 * ε₀)
    (hM : (ModelM.game μ α r ε₀ 0).IsEquilibrium sM (xM, wM))
    (hS : (ModelS.game μ α r ε₀ 0).IsEquilibrium sS (xS, wS)) :
    ModelM.manufacturerProfit μ α r ε₀ 0 xM wM (sM (xM, wM)) >
        ModelS.manufacturerProfit μ α r ε₀ 0 xS wS (sS (xS, wS)) ∧
      ModelS.supplierProfit μ α ε₀ 0 xS wS (sS (xS, wS)) >
        ModelM.supplierProfit μ α ε₀ 0 xM wM (sM (xM, wM)) := by
          obtain ⟨hMf, hMa, hMopt⟩ := hM
          obtain ⟨hSf, hSa, hSopt⟩ := hS
          have hr0 : 0 ≤ r := by
            by_contra h
            rw [not_le] at h
            nlinarith
          have hrμ : 0 ≤ r * μ := by nlinarith
          have hmemM : ((ε₀, (0:ℝ)) : ℝ × ℝ) ∈ (ModelM.game μ α r ε₀ 0).leaderFeasible :=
            ⟨hε₀.le, le_refl _, hr0⟩
          have hmemS : ((ε₀, r) : ℝ × ℝ) ∈ (ModelS.game μ α r ε₀ 0).leaderFeasible :=
            ⟨hε₀.le, hr0, le_refl _⟩
          have h1 := hMopt _ hmemM
          have h2 := hSopt _ hmemS
          have y1 : 0 ≤ sM (ε₀, 0) ε₀ := by
            have := (hMf _ hmemM ε₀ (by simp [ModelM.game])).1
            simpa [ModelM.game, ModelS.game] using this
          have y2 : 0 ≤ sS (ε₀, r) ε₀ := by
            have := (hSf _ hmemS ε₀ (by simp [ModelS.game])).1
            simpa [ModelM.game, ModelS.game] using this
          simp only [ModelM.game, ModelS.game, ModelM.manufacturerProfit, ModelS.manufacturerProfit,
            ModelS.supplierProfit, ModelM.supplierProfit, supplierStageProfit, manufacturerStageProfit,
            demand, add_zero, sub_zero] at h1 h2 ⊢
          have e1 : min (ε₀ + sM (ε₀, 0) ε₀ + α * ε₀ * sM (ε₀, 0) ε₀) ε₀ = ε₀ := by
            apply min_eq_right
            have : 0 ≤ α * ε₀ * sM (ε₀, 0) ε₀ := by positivity
            linarith
          have e2 : min (sS (ε₀, r) ε₀ + ε₀ + α * sS (ε₀, r) ε₀ * ε₀) ε₀ = ε₀ := by
            apply min_eq_right
            have : 0 ≤ α * sS (ε₀, r) ε₀ * ε₀ := by positivity
            linarith
          rw [e1] at h1
          rw [e2] at h2
          have m1 := min_le_right (xM + sM (xM, wM) ε₀ + α * xM * sM (xM, wM) ε₀) ε₀
          have m2 := min_le_right (sS (xS, wS) ε₀ + xS + α * sS (xS, wS) ε₀ * xS) ε₀
          set a := min (xM + sM (xM, wM) ε₀ + α * xM * sM (xM, wM) ε₀) ε₀
          set b := min (sS (xS, wS) ε₀ + xS + α * sS (xS, wS) ε₀ * xS) ε₀
          have k1 : 0 ≤ r * μ * (ε₀ - a) := mul_nonneg hrμ (by linarith)
          have k2 : 0 ≤ r * μ * (ε₀ - b) := mul_nonneg hrμ (by linarith)
          have k3 : ε₀ * ε₀ < r * μ * ε₀ := by nlinarith
          constructor
          · nlinarith [sq_nonneg (sS (xS, wS) ε₀), sq_nonneg (sM (xM, wM) ε₀), sq_nonneg xS, sq_nonneg xM]
          · nlinarith [sq_nonneg (sS (xS, wS) ε₀), sq_nonneg (sM (xM, wM) ε₀), sq_nonneg xS, sq_nonneg xM]

end ComplementarySourcing.Supplement

theorem solution : type_of% @ComplementarySourcing.Supplement.theorem_a2_p2o_stage3 := @ComplementarySourcing.Supplement.theorem_a2_p2o_stage3
