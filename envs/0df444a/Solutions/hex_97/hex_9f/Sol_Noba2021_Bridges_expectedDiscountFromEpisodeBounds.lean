-- Prove2me | solution 1 for Noba2021.Bridges.expectedDiscountFromEpisodeBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:46:09.855681+00:00
-- url     : https://prove2.me/submissions/9b69d9c0-cb24-4390-addb-2d67d5d9a02e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_bd.hex_f2.Thm_Noba2021_Bridges_expectedDiscountedRenewalMass
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0 < q)
    (U D : ℕ → Ω → WithTop ℝ≥0)
    (hU : ∀ i, Measurable (U i)) (hD : ∀ i, Measurable (D i))
    (hUS : Summable (fun i => ∫ ω, disc q (U i ω) ∂P))
    (hDS : Summable (fun i => ∫ ω, disc q (D i ω) ∂P))
    (J : Ω → ℝ≥0∞)
    (h : ∀ᵐ ω ∂P, (∑' i, ENNReal.ofReal (disc q (D i ω))) ≤ J ω ∧
                   J ω ≤ (∑' i, ENNReal.ofReal (disc q (U i ω)))) :
    (∑' i, ∫ ω, disc q (D i ω) ∂P) ≤ (∫⁻ ω, J ω ∂P).toReal ∧
    (∫⁻ ω, J ω ∂P).toReal ≤ ∑' i, ∫ ω, disc q (U i ω) ∂P := by
  let a := ∑' i, ∫ ω, disc q (D i ω) ∂P
  let b := ∑' i, ∫ ω, disc q (U i ω) ∂P
  let K := ∫⁻ ω, J ω ∂P
  have ha := (Noba2021.Bridges.expectedDiscountedRenewalMass P q hq D hD hDS).1
  have hb := (Noba2021.Bridges.expectedDiscountedRenewalMass P q hq U hU hUS).1
  have h₁ : ENNReal.ofReal a ≤ K := ha ▸ lintegral_mono_ae (h.mono fun _ h => h.1)
  have h₂ : K ≤ ENNReal.ofReal b := hb ▸ lintegral_mono_ae (h.mono fun _ h => h.2)
  have hf : K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂
  have hnon (T : ℕ → Ω → WithTop ℝ≥0) : 0 ≤ ∑' i, ∫ ω, disc q (T i ω) ∂P := by
    refine tsum_nonneg (fun i => integral_nonneg (fun ω => ?_))
    unfold disc
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hna : 0 ≤ a := hnon D
  have hnb : 0 ≤ b := hnon U
  change a ≤ K.toReal ∧ K.toReal ≤ b
  constructor
  · simpa only [ENNReal.toReal_ofReal hna] using ENNReal.toReal_mono hf h₁
  · simpa only [ENNReal.toReal_ofReal hnb] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂
