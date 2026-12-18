-- Prove2me | solution 1 for UnanimousConsent.section_6_2_pivotal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:04:43.721094+00:00
-- url     : https://prove2.me/submissions/57e365a8-5b4d-495a-a772-a5ada99d8014

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_a3.hex_75.Def_UnanimousConsent_MultiAgent

open MeasureTheory Set
namespace UnanimousConsent

lemma acc_meas_aux (E : Env) (hE : E.Standing) (Θ₁ : Set ℝ) :
    MeasurableSet {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := by
  have := hE.G_prob
  have hm : Measurable (fun l => ∫ θ in Θ₁, E.v θ l ∂E.G) :=
    (StronglyMeasurable.integral_prod_left (μ := E.G.restrict Θ₁)
      hE.v_meas.stronglyMeasurable).measurable
  exact hE.Λ_meas.inter (measurableSet_le measurable_const hm)

lemma gain_mono_aux (E : Env) (hE : E.Standing) (Θ₁ : Set ℝ) (hΘ : MeasurableSet Θ₁)
    (hsub : Θ₁ ⊆ stateSpace) {x y : ℝ} (hx : x ∈ E.Λ) (hy : y ∈ E.Λ) (hxy : x ≤ y) :
    ∫ θ in Θ₁, E.v θ x ∂E.G ≤ ∫ θ in Θ₁, E.v θ y ∂E.G := by
  have := hE.G_prob
  obtain ⟨C, hC⟩ := hE.v_bdd
  have hint : ∀ z ∈ E.Λ, IntegrableOn (fun θ => E.v θ z) Θ₁ E.G := by
    intro z hz
    refine IntegrableOn.of_bound (measure_lt_top _ _) ?_ C ?_
    · exact (hE.v_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · rw [ae_restrict_iff' hΘ]
      exact Filter.Eventually.of_forall fun θ hθ => by
        simpa [Real.norm_eq_abs] using hC θ (hsub hθ) z hz
  exact setIntegral_mono_on (hint x hx) (hint y hy) hΘ fun θ hθ =>
    (hE.v_strictMono θ (hsub hθ)).monotoneOn hx hy hxy

end UnanimousConsent

open UnanimousConsent

theorem solution (E : Env) (hE : E.Standing) (n : ℕ) (hn : 1 ≤ n)
    (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q] (hQ : ∀ i, Q {l | l i ∉ E.Λ} = 0) :
    ({ E with F := pivotalLaw Q } : Env).Standing ∧
      ∀ Θ₁ : Set ℝ, MeasurableSet Θ₁ → Θ₁ ⊆ stateSpace →
        Q.real (allAccept E Θ₁) =
            (pivotalLaw Q).real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} ∧
          multiObj E Q Θ₁ = ({ E with F := pivotalLaw Q } : Env).J Θ₁ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfm : Measurable (fun l : Fin n → ℝ => ⨅ i, l i) :=
    Measurable.iInf fun i => measurable_pi_apply i
  -- almost surely every type lies in Λ
  have hall : ∀ᵐ l ∂Q, ∀ i, l i ∈ E.Λ := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    exact hQ i
  have hmin_mem : ∀ l : Fin n → ℝ, (∀ i, l i ∈ E.Λ) → (⨅ i, l i) ∈ E.Λ := by
    intro l hl
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := l)
    rw [← hi]; exact hl i
  have hprob : IsProbabilityMeasure (pivotalLaw Q) := by
    unfold pivotalLaw
    exact Measure.isProbabilityMeasure_map hfm.aemeasurable
  refine ⟨?_, ?_⟩
  · refine
      { G_prob := hE.G_prob, G_supp := hE.G_supp, G_density := hE.G_density,
        Λ_meas := hE.Λ_meas, F_prob := hprob, F_supp := ?_, u_meas := hE.u_meas,
        u_bdd := hE.u_bdd, u_neg := hE.u_neg, u_pos := hE.u_pos, v_meas := hE.v_meas,
        v_bdd := hE.v_bdd, v_strictMono := hE.v_strictMono, v_neg := hE.v_neg,
        v_pos := hE.v_pos }
    show (pivotalLaw Q) E.Λᶜ = 0
    unfold pivotalLaw
    rw [Measure.map_apply hfm hE.Λ_meas.compl]
    rw [← ae_iff.mp (show ∀ᵐ l ∂Q, (⨅ i, l i) ∈ E.Λ from hall.mono fun l hl => hmin_mem l hl)]
    rfl
  · intro Θ₁ hΘ hsub
    have hS := acc_meas_aux E hE Θ₁
    have key : Q.real (allAccept E Θ₁) =
        (pivotalLaw Q).real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := by
      unfold pivotalLaw
      rw [measureReal_def, measureReal_def, Measure.map_apply hfm hS]
      congr 1
      apply measure_congr
      filter_upwards [hall] with l hl
      apply propext
      change (∀ i, l i ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ (l i) ∂E.G) ↔
        ((⨅ i, l i) ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ (⨅ i, l i) ∂E.G)
      obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite (f := l)
      constructor
      · intro h
        rw [← hi0]; exact h i0
      · intro h i
        refine ⟨hl i, h.2.trans ?_⟩
        rw [← hi0] at h ⊢
        exact gain_mono_aux E hE Θ₁ hΘ hsub (hl i0) (hl i)
          (hi0 ▸ ciInf_le (Finite.bddBelow_range l) i)
    refine ⟨key, ?_⟩
    unfold multiObj Env.J
    rw [key]
