-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalFrozenPaidMonoCap
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T23:33:03.344397+00:00
-- url     : https://prove2.me/submissions/fa35e274-6e0e-4005-9f83-4695d9bacf07

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The actual accumulated payable mass, frozen at a finite closed stopped
horizon. At positive ruin this excludes the payment right atom. At zero it
includes the admissible initial atom, even if ruin is immediate. -/
noncomputable def classicalFrozenPaidMonoCapAux (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (θ t : ℝ≥0) : ℝ :=
  if t < θ then rightLimit D t ω
  else if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then rightLimit D θ ω
  else D θ ω

private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)

private theorem rightLimit_le_later
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {s t : ℝ≥0} (hst : s < t) :
    rightLimit D s ω ≤ D t ω := by
  unfold rightLimit
  exact ciInf_le ⟨D s ω, by
    rintro _ ⟨u, rfl⟩
    exact hD.2.1 ω u.property.le⟩ (⟨t, hst⟩ : Ioi s)

theorem solution (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ) (x B : ℝ)
    (hD : IsAdmissible X x D) (ω : Ω) (θ : ℝ≥0)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hB : ∀ t ≤ θ, x + X.X t ω ≤ B) :
    Monotone (classicalFrozenPaidMonoCapAux X D x ω θ) ∧
      ∀ t, 0 ≤ classicalFrozenPaidMonoCapAux X D x ω θ t ∧
        classicalFrozenPaidMonoCapAux X D x ω θ t ≤ B := by
  obtain ⟨hstrat, hadm⟩ := hD
  -- Right limits are monotone: `RL s ≤ D t ≤ RL t` for `s < t`.
  have hRLmono : ∀ {s t : ℝ≥0}, s ≤ t → rightLimit D s ω ≤ rightLimit D t ω := by
    intro s t hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact le_trans (rightLimit_le_later D hstrat ω hlt)
        (at_le_rightLimit D hstrat ω t)
  -- Right limits are nonnegative since `D 0 = 0 ≤ D t ≤ RL t`.
  have hRLnn : ∀ t : ℝ≥0, 0 ≤ rightLimit D t ω := by
    intro t
    have h1 : D 0 ω ≤ D t ω := hstrat.2.1 ω zero_le
    have h2 : D t ω ≤ rightLimit D t ω := at_le_rightLimit D hstrat ω t
    rw [hstrat.1 ω] at h1
    linarith
  -- Admissibility bounds the right limit by the uncontrolled reserve.
  have hRLle : ∀ {t : ℝ≥0}, (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → t ≤ θ →
      rightLimit D t ω ≤ B := by
    intro t ht htθ
    have h := hadm ω t ht
    unfold riskProcess at h
    have hb := hB t htθ
    linarith
  have hRLltθ : ∀ {t : ℝ≥0}, t < θ → rightLimit D t ω ≤ B := by
    intro t ht
    have hlt : (t : ℝ≥0∞) < ruinTime X x D ω :=
      lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr ht) hθ
    exact hRLle (Or.inr hlt) ht.le
  -- In the frozen-at-ruin branch the value is `D θ`. Its bound `D θ ≤ B`
  -- comes from left-continuity of `D` and `D s ≤ B` for `s < θ`.
  have hDθle : (¬(θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω)) → D θ ω ≤ B := by
    intro hcond
    have hθne : θ ≠ 0 := fun h => hcond (Or.inl h)
    have hθposNN : 0 < θ := lt_of_le_of_ne zero_le (Ne.symm hθne)
    have hθpos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθposNN
    apply le_of_forall_pos_le_add
    intro ε hε
    have hcont := hstrat.2.2.1 ω θ
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδpos, hδ⟩ := hcont ε hε
    have hmaxlt : max (0 : ℝ) ((θ : ℝ) - δ / 2) < (θ : ℝ) := by
      apply max_lt hθpos
      linarith
    obtain ⟨r, hr1, hr2⟩ := exists_between hmaxlt
    have hr0 : 0 ≤ r := le_trans (le_max_left _ _) hr1.le
    have hr3 : (θ : ℝ) - δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr1
    set s : ℝ≥0 := Real.toNNReal r with hsdef
    have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr0
    have hslt : s < θ := by
      have hlt : (s : ℝ) < (θ : ℝ) := by rw [hs_coe]; exact hr2
      exact_mod_cast hlt
    have hsdist : dist s θ < δ := by
      rw [NNReal.dist_eq, hs_coe, abs_of_neg (sub_neg.mpr hr2)]
      linarith
    have hdistD : dist (D s ω) (D θ ω) < ε := hδ (mem_Iic.mpr hslt.le) hsdist
    have hDsle : D s ω ≤ B :=
      le_trans (at_le_rightLimit D hstrat ω s) (hRLltθ hslt)
    rw [Real.dist_eq] at hdistD
    have habs := abs_lt.mp hdistD
    linarith
  -- Monotonicity and the two-sided bound, by unfolding the frozen payment.
  have hf_app : ∀ t : ℝ≥0, classicalFrozenPaidMonoCapAux X D x ω θ t =
      (if t < θ then rightLimit D t ω
       else if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then rightLimit D θ ω
       else D θ ω) := fun _ => rfl
  constructor
  · intro a b hab
    rw [hf_app a, hf_app b]
    by_cases haθ : a < θ
    · by_cases hbθ : b < θ
      · rw [if_pos haθ, if_pos hbθ]
        exact hRLmono hab
      · rw [if_pos haθ, if_neg hbθ]
        by_cases hc : θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω
        · rw [if_pos hc]
          exact hRLmono haθ.le
        · rw [if_neg hc]
          exact rightLimit_le_later D hstrat ω haθ
    · have hbθ : ¬ b < θ := fun hb => haθ (lt_of_le_of_lt hab hb)
      rw [if_neg haθ, if_neg hbθ]
  · intro t
    rw [hf_app t]
    by_cases htθ : t < θ
    · rw [if_pos htθ]
      exact ⟨hRLnn t, hRLltθ htθ⟩
    · rw [if_neg htθ]
      by_cases hc : θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω
      · rw [if_pos hc]
        refine ⟨hRLnn θ, ?_⟩
        rcases hc with hθ0 | hθlt
        · exact hRLle (Or.inl hθ0) le_rfl
        · exact hRLle (Or.inr hθlt) le_rfl
      · rw [if_neg hc]
        refine ⟨?_, hDθle hc⟩
        have h1 : D 0 ω ≤ D θ ω := hstrat.2.1 ω zero_le
        rw [hstrat.1 ω] at h1
        exact h1
