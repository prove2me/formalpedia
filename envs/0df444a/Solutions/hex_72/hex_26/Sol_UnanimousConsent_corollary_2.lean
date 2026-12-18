-- Prove2me | solution 1 for UnanimousConsent.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:02:41.856485+00:00
-- url     : https://prove2.me/submissions/4e348ace-609b-4df8-a444-c3f24ef552e5

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar

open MeasureTheory Set
namespace UnanimousConsent

/-- `u` is `G`-integrable under the standing assumptions. -/
lemma integrable_u_aux (E : Env) (hE : E.Standing) : Integrable E.u E.G := by
  have := hE.G_prob
  obtain ⟨C, hC⟩ := hE.u_bdd
  refine Integrable.of_bound hE.u_meas.aestronglyMeasurable C ?_
  have : ∀ᵐ θ ∂E.G, θ ∈ stateSpace := by
    rw [ae_iff]; exact hE.G_supp
  filter_upwards [this] with θ hθ
  simpa [Real.norm_eq_abs] using hC θ hθ

/-- `J` is bounded above under the standing assumptions. -/
lemma J_le_bound_aux (E : Env) (hE : E.Standing) :
    ∃ C : ℝ, ∀ Θ₁, Θ₁ ⊆ stateSpace → E.J Θ₁ ≤ C := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨C, hC⟩ := hE.u_bdd
  refine ⟨C, fun Θ₁ hΘ₁ => ?_⟩
  have hn : ‖∫ θ in Θ₁, E.u θ ∂E.G‖ ≤ C * E.G.real Θ₁ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun θ hθ => by simpa [Real.norm_eq_abs] using hC θ (hΘ₁ hθ))
  have hC0 : 0 ≤ C := by
    obtain ⟨θ, hθ, _⟩ := hE.u_neg
    exact (abs_nonneg _).trans (hC θ hθ)
  have hG1 : E.G.real Θ₁ ≤ 1 := measureReal_le_one
  have hF0 : 0 ≤ E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := measureReal_nonneg
  have hF1 : E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} ≤ 1 := measureReal_le_one
  unfold Env.J
  have h1 : (∫ θ in Θ₁, E.u θ ∂E.G) ≤ C := by
    have := (Real.norm_eq_abs _ ▸ hn)
    have := le_abs_self (∫ θ in Θ₁, E.u θ ∂E.G)
    nlinarith
  rcases le_total 0 (∫ θ in Θ₁, E.u θ ∂E.G) with h | h
  · nlinarith
  · nlinarith

lemma bddAbove_J_aux (E : Env) (hE : E.Standing) :
    BddAbove (E.J '' {Θ₁ | E.PStarFeasible Θ₁}) := by
  obtain ⟨C, hC⟩ := J_le_bound_aux E hE
  refine ⟨C, ?_⟩
  rintro _ ⟨Θ₁, hΘ₁, rfl⟩
  exact hC Θ₁ hΘ₁.2.1

lemma J_le_optValue_aux (E : Env) (hE : E.Standing) {Θ₁ : Set ℝ} (h : E.PStarFeasible Θ₁) :
    E.J Θ₁ ≤ E.optValue :=
  le_csSup (bddAbove_J_aux E hE) ⟨Θ₁, h, rfl⟩

lemma optValue_eq_of_solves_aux (E : Env) (hE : E.Standing) {Θ₁ : Set ℝ}
    (h : E.SolvesPStar Θ₁) : E.optValue = E.J Θ₁ := by
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨Θ₁, h.1⟩) ?_
    rintro _ ⟨Θ, hΘ, rfl⟩
    exact h.2 Θ hΘ
  · exact J_le_optValue_aux E hE h.1

end UnanimousConsent

open UnanimousConsent

theorem solution (E : Env) (hE : E.Standing) (ut : ℝ → ℝ)
    (hEt : ({ E with u := ut } : Env).Standing) (Θ₁ : Set ℝ) (hΘ₁ : E.SolvesPStar Θ₁)
    (hle : ∀ θ ∈ stateSpace \ Θ₁, ut θ ≤ E.u θ) (heq : ∀ θ ∈ Θ₁, ut θ = E.u θ) :
    E.optValue ≤ ({ E with u := ut } : Env).optValue := by
  set Et : Env := { E with u := ut } with hEt_def
  have hmeas : MeasurableSet Θ₁ := hΘ₁.1.1
  have hsub : Θ₁ ⊆ stateSpace := hΘ₁.1.2.1
  have hiu : Integrable E.u E.G := integrable_u_aux E hE
  have hiut : Integrable ut E.G := integrable_u_aux Et hEt
  have hfeas : Et.PStarFeasible Θ₁ := by
    refine ⟨hmeas, hsub, fun hne => ?_⟩
    have h1 := hΘ₁.1.2.2 hne
    have h2 : ∫ θ in stateSpace \ Θ₁, ut θ ∂E.G ≤ ∫ θ in stateSpace \ Θ₁, E.u θ ∂E.G :=
      setIntegral_mono_on hiut.integrableOn hiu.integrableOn
        ((measurableSet_Icc).diff hmeas) hle
    exact h2.trans h1
  have hJ : Et.J Θ₁ = E.J Θ₁ := by
    unfold Env.J
    congr 1
    exact setIntegral_congr_fun hmeas heq
  rw [optValue_eq_of_solves_aux E hE hΘ₁, ← hJ]
  exact J_le_optValue_aux Et hEt hfeas

