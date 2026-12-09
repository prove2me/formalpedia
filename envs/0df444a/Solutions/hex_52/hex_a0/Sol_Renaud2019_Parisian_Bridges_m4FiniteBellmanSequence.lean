-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FiniteBellmanSequence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:10:14.392794+00:00
-- url     : https://prove2.me/submissions/a15cf9ca-4702-4966-8b17-99c2e5737f35

import Theorems.hex_05.hex_f7.Thm_Renaud2019_Parisian_Bridges_m4SingleStepKillingKernel
import Theorems.hex_00.hex_e8.Thm_Renaud2019_Parisian_Bridges_m4RationalBellmanAction
import Theorems.hex_93.hex_f6.Thm_Renaud2019_Parisian_Bridges_m4FiniteBellmanLinearGrowth
import Theorems.hex_8f.hex_04.Thm_Renaud2019_Parisian_Bridges_m4LevyPositiveIncrementIntegrable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Finite-horizon Parisian Bellman envelopes are measurable, monotone,
and finite for all reserves; they use only one-interval Lévy and
occupation kernels. Both real and rational actions give the same envelope. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (h : ℝ≥0)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let w (z : ℝ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal))
    let C (V : ℝ → ℝ≥0∞) (z : ℝ) := ∫⁻ ω, w z ω * V (z+L.X h ω) ∂P
    let V : ℕ → ℝ → ℝ≥0∞ := Nat.rec (fun _ => 0) (fun _ B x =>
      ⨆ d : ℚ, if 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x then
        ENNReal.ofReal (d:ℝ)+C B (x-(d:ℝ)) else 0)
    ∀ j, Measurable (V j) ∧ Monotone (V j) ∧ (∀ x, V j x ≠ ⊤) ∧
      ∀ x, V (j+1) x = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x),
        ENNReal.ofReal d+C (V j) (x-d) := by
  letI : IsProbabilityMeasure P := L.isProbability
  dsimp only
  let w (z : ℝ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
    (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal))
  let C (V : ℝ → ℝ≥0∞) (z : ℝ) := ∫⁻ ω, w z ω * V (z+L.X h ω) ∂P
  let V : ℕ → ℝ → ℝ≥0∞ := Nat.rec (fun _ => 0) (fun _ B x =>
    ⨆ d : ℚ, if 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x then
      ENNReal.ofReal (d:ℝ)+C B (x-(d:ℝ)) else 0)
  have hw (z : ℝ) (ω : Ω) : w z ω ≤ 1 := by
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr _)
    change -q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal ≤ 0
    exact sub_nonpos_of_le (le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) h.2)
      (mul_nonneg hp ENNReal.toReal_nonneg))
  have hK (F : ℝ → ℝ≥0∞) (hF : Measurable F) (hFm : Monotone F) :
      Measurable (C F) ∧ Monotone (C F) := by
    obtain ⟨G,hG,hMon,hEq⟩ := Bridges.m4SingleStepKillingKernel h p q hp F hFm hF
    let X (ω : Ω) := fun t => L.X t ω
    have hX : Measurable X := measurable_pi_lambda _ fun t => (L.adapted t).mono (𝓕.le _) le_rfl
    have hM : Measurable (fun z : ℝ × Ω => G (z.1,X z.2)) :=
      hG.comp (measurable_fst.prodMk (hX.comp measurable_snd))
    have hC (z : ℝ) : C F z = ∫⁻ ω, G (z,X ω) ∂P := by
      apply lintegral_congr
      intro ω
      rw [hEq (X ω) (L.rightCont ω) z]
      rfl
    refine ⟨?_,?_⟩
    · rw [show C F = (fun z => ∫⁻ ω, G (z,X ω) ∂P) from funext hC]
      exact hM.lintegral_prod_right' (ν := P)
    · intro a b hab
      rw [hC,hC]
      exact lintegral_mono fun ω => hMon (X ω) hab
  have hEnv (j : ℕ) (hm : Measurable (V j)) (hmon : Monotone (V j)) :
      Measurable (V (j+1)) ∧ Monotone (V (j+1)) ∧
        ∀ x, V (j+1) x = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C (V j) (x-d) :=
    let H := hK (V j) hm hmon
    Bridges.m4RationalBellmanAction (C (V j)) H.2 H.1
  let E : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max 0 (L.X h ω)) ∂P
  have hE : E ≠ ⊤ := (Bridges.m4LevyPositiveIncrementIntegrable L h).ne
  have HX : Measurable (L.X h) := (L.adapted h).mono (𝓕.le _) le_rfl
  have B (j : ℕ) : Measurable (V j) ∧ Monotone (V j) ∧
      ∃ c K : ℝ≥0∞, c ≠ ⊤ ∧ K ≠ ⊤ ∧ ∀ z, V j z ≤ c*ENNReal.ofReal (max 0 z)+K := by
    induction j with
    | zero => exact ⟨measurable_const,monotone_const,0,0,ENNReal.zero_ne_top,ENNReal.zero_ne_top,fun _ => zero_le⟩
    | succ j ih =>
      obtain ⟨hm,hmon,c,K,hc,hK',hV⟩ := ih
      obtain ⟨hm',hmon',he⟩ := hEnv j hm hmon
      refine ⟨hm',hmon',c+1,K+c*E,ENNReal.add_ne_top.mpr ⟨hc,ENNReal.one_ne_top⟩,
        ENNReal.add_ne_top.mpr ⟨hK',ENNReal.mul_ne_top hc hE⟩,?_⟩
      intro z
      rw [he z]
      exact Bridges.m4FiniteBellmanLinearGrowth P (L.X h) HX w hw (V j) c K hV z
  intro j
  obtain ⟨hm,hmon,c,K,hc,hK',hV⟩ := B j
  refine ⟨hm,hmon,fun x => ne_of_lt ((hV x).trans_lt ?_), (hEnv j hm hmon).2.2⟩
  exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top,hK'⟩)
