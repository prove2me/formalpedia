-- Prove2me | solution 1 for PlaceboDiscontinuity.theorem_2_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:26:18.396798+00:00
-- url     : https://prove2.me/submissions/d94e3eab-4e42-444f-88b6-f6baac3b9b51
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
import Theorems.hex_da.hex_c6.Thm_PlaceboDiscontinuity_corollary_2
import Theorems.hex_9c.hex_49.Thm_PlaceboDiscontinuity_theorem_2_tau_identified
import Theorems.hex_ec.hex_8f.Thm_PlaceboDiscontinuity_theorem_2_score_clt
import Theorems.hex_72.hex_f9.Thm_PlaceboDiscontinuity_theorem_2_variance_consistent
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

/-- The distribution function of a law without an atom at `x` is continuous at `x`. -/
theorem T2sk_cdf_continuousAt (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (hx : μ {x} = 0) :
    ContinuousAt (cdf μ) x := by
  have hmono : Monotone (cdf μ) := monotone_cdf μ
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim]
  have hs := (cdf μ).measure_singleton x
  rw [measure_cdf, hx] at hs
  have hr : Function.rightLim (cdf μ) x = cdf μ x := (cdf μ).rightLim_eq x
  have hl : Function.leftLim (cdf μ) x ≤ cdf μ x := hmono.leftLim_le le_rfl
  have h0 : cdf μ x - Function.leftLim (cdf μ) x ≤ 0 := by
    have := (ENNReal.ofReal_eq_zero.mp hs.symm)
    exact this
  rw [hr]; linarith

/-- The `N(0, V)` law has no atom at a point `x` with `0 < V ∨ x ≠ 0`. -/
theorem T2sk_gauss_noatom (V x : ℝ) (h : 0 < V ∨ x ≠ 0) :
    gaussianReal 0 V.toNNReal {x} = 0 := by
  rcases h with h | h
  · have : V.toNNReal ≠ 0 := by simpa using h
    have := nullSingletonClass_gaussianReal (μ := 0) this
    exact measure_singleton (μ := gaussianReal 0 V.toNNReal) x
  · by_cases hV : V.toNNReal = 0
    · rw [hV, gaussianReal_zero_var]
      simp [h.symm]
    · have := nullSingletonClass_gaussianReal (μ := 0) hV
      exact measure_singleton (μ := gaussianReal 0 V.toNNReal) x

/-- Slutsky's lemma (additive form, outer probabilities): if `S_n →d N(0, V)` and `A_n →p 0`, then
`S_n + A_n →d N(0, V)`. -/
theorem T2sk_slutsky {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (S A : ℕ → Ω → ℝ) (V : ℝ) (hS : ConvInDistNormal P S V) (hA : ConvInProb P A 0) :
    ConvInDistNormal P (fun n ω => S n ω + A n ω) V := by
  refine ⟨hS.1, fun x hx => ?_⟩
  set F := cdf (gaussianReal 0 V.toNNReal)
  have hcont : ContinuousAt F x := T2sk_cdf_continuousAt _ x (T2sk_gauss_noatom V x hx)
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ0, hδ0, hF⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (by linarith)
  -- choose δ
  obtain ⟨δ, hδ, hδ0', hδx⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ0 ∧ (0 < V ∨ (x + δ ≠ 0 ∧ x - δ ≠ 0)) := by
    rcases hx with hV | hx0
    · exact ⟨δ0 / 2, by linarith, by linarith, Or.inl hV⟩
    · have hxa : 0 < |x| := abs_pos.mpr hx0
      set δ := min (δ0 / 2) (|x| / 2) with hδdef
      have hδp : 0 < δ := lt_min (by linarith) (by positivity)
      have hδx : δ < |x| := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨δ, hδp, lt_of_le_of_lt (min_le_left _ _) (by linarith), Or.inr ⟨?_, ?_⟩⟩
      · intro h0
        have : x = -δ := by linarith
        rw [this, abs_neg, abs_of_pos hδp] at hδx; linarith
      · intro h0
        have : x = δ := by linarith
        rw [this, abs_of_pos hδp] at hδx; linarith
  have hxp : 0 < V ∨ x + δ ≠ 0 := by rcases hδx with h | h; exact Or.inl h; exact Or.inr h.1
  have hxm : 0 < V ∨ x - δ ≠ 0 := by rcases hδx with h | h; exact Or.inl h; exact Or.inr h.2
  have hup := Metric.tendsto_atTop.mp (hS.2 (x + δ) hxp) (η / 4) (by linarith)
  have hlo := Metric.tendsto_atTop.mp (hS.2 (x - δ) hxm) (η / 4) (by linarith)
  have hAr : Tendsto (fun n => (P {ω | δ ≤ |A n ω - 0|}).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hA δ hδ)
    simpa [Function.comp_def] using this
  have ha := Metric.tendsto_atTop.mp hAr (η / 4) (by linarith)
  obtain ⟨N1, hN1⟩ := hup
  obtain ⟨N2, hN2⟩ := hlo
  obtain ⟨N3, hN3⟩ := ha
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have h3 := hN3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  rw [Real.dist_eq] at h1 h2 h3
  rw [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h3
  have hFp := hF (show dist (x + δ) x < δ0 by rw [Real.dist_eq]; simp [abs_of_pos hδ]; exact hδ0')
  have hFm := hF (show dist (x - δ) x < δ0 by rw [Real.dist_eq]; simp [abs_of_pos hδ]; exact hδ0')
  rw [Real.dist_eq] at hFp hFm
  -- set inclusions
  have hsub1 : {ω | S n ω + A n ω ≤ x} ⊆ {ω | S n ω ≤ x + δ} ∪ {ω | δ ≤ |A n ω - 0|} := by
    intro ω hω
    by_cases h : δ ≤ |A n ω - 0|
    · exact Or.inr h
    · left
      simp only [sub_zero, not_le] at h
      have := (abs_lt.mp h).1
      simp only [mem_setOf_eq] at hω ⊢; linarith
  have hsub2 : {ω | S n ω ≤ x - δ} ⊆ {ω | S n ω + A n ω ≤ x} ∪ {ω | δ ≤ |A n ω - 0|} := by
    intro ω hω
    by_cases h : δ ≤ |A n ω - 0|
    · exact Or.inr h
    · left
      simp only [sub_zero, not_le] at h
      have := (abs_lt.mp h).2
      simp only [mem_setOf_eq] at hω ⊢; linarith
  have hm1 : (P {ω | S n ω + A n ω ≤ x}).toReal ≤
      (P {ω | S n ω ≤ x + δ}).toReal + (P {ω | δ ≤ |A n ω - 0|}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono hsub1).trans (measure_union_le _ _))
  have hm2 : (P {ω | S n ω ≤ x - δ}).toReal ≤
      (P {ω | S n ω + A n ω ≤ x}).toReal + (P {ω | δ ≤ |A n ω - 0|}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono hsub2).trans (measure_union_le _ _))
  rw [Real.dist_eq]
  rw [abs_lt] at h1 h2 hFp hFm ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hFp.1, hFp.2, hFm.1, hFm.2]

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε)
    (hcut : ∀ j : Fin q, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.2.1 j) (O.obs O.dstar) ∧
      Tendsto (O.muW j) (𝓝[>] 0) (𝓝 (O.muW j 0)))
    (hsharp : M.IsSharp ε) (hW : M.PlaceboOutcomeAtCutoff ε)
    (hinv : (∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det ∧
      IsUnit (O.Psi2 K s).det) ∧ IsUnit (O.Gamma2 K Side.plus).det) :
    ConvInDistNormal P (fun n ω => Real.sqrt (n * (bwSeq ch n)) * ((tuningAt K O.dstar ch cb n).tauHatRbc (path X ω) n - M.tau0))
        (O.Vvar K ch cb g γ) ∧
      ConvInProb P (fun n ω => (tuningAt K O.dstar ch cb n).VHat γ (path X ω) n) (O.Vvar K ch cb g γ) := by
  haveI : IsProbabilityMeasure P := hc.sample.1
  have hb := theorem_2_tau_identified M O P X ε Zε K ch cb g γ hc hcut hsharp hW
  have hcor := corollary_2 M O P X ε Zε K ch cb g γ hc hui hinv
  have hclt := theorem_2_score_clt M O P X ε Zε K ch cb g γ hc hui hsharp hinv
  have hv := theorem_2_variance_consistent M O P X ε Zε K ch cb g γ hc hui hsharp hinv
  refine ⟨?_, hv⟩
  rw [← hb]
  have hsum := T2sk_slutsky P _ _ _ hclt hcor
  convert hsum using 3 with n ω
  ring
