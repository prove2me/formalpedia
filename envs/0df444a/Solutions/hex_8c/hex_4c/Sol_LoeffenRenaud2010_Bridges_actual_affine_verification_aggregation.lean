-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_affine_verification_aggregation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:21:30.178455+00:00
-- url     : https://prove2.me/submissions/8aa4bd50-fb19-4e12-bd3a-3546afbd02a8

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q S K : ℝ) (v : ℝ → ℝ)
    (hC : ContinuousOn v (Ici 0))
    (hreg : ∀ t > 0, DifferentiableAt ℝ v t)
    (hS : S ≤ v 0) (hD : ∀ t > 0, 1 ≤ deriv v t)
    (D : ℝ → ℝ≥0 → Ω → ℝ)
    (hadm : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.admissible X x (D x))
    (hv : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.strategyValue X q x S K (D x) = (v x : EReal))
    (hUpper : ∀ x ≥ (0 : ℝ), ∀ A : ℝ≥0 → Ω → ℝ, LoeffenRenaud2010.admissible X x A →
      LoeffenRenaud2010.strategyValue X q x S K A ≤ (v x : EReal)) :
    ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.valueFunction X q x S K = (v x : EReal) := by
  let f := fun t => v t-t
  have hc : ContinuousOn f (Ici 0) := hC.sub continuous_id.continuousOn
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hc ?_ ?_
    · rw [interior_Ici]
      intro t ht
      exact ((hreg t ht).sub differentiableAt_id).differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have hh : HasDerivAt f (deriv v t-1) t := (hreg t ht).hasDerivAt.sub (hasDerivAt_id t)
      rw [hh.deriv]
      exact sub_nonneg.mpr (hD t ht)
  intro x hx
  have hL : x+S ≤ v x := by
    have H := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show x ∈ Ici 0 from hx) hx
    dsimp [f] at H
    linarith
  rw [LoeffenRenaud2010.valueFunction,if_neg (not_lt_of_ge hx)]
  refine le_antisymm (max_le ?_ (iSup_le fun A => iSup_le fun hA => hUpper x hx A hA)) ?_
  · exact_mod_cast hL
  · have hb : (v x : EReal) ≤
        ⨆ (A : ℝ≥0 → Ω → ℝ) (_ : LoeffenRenaud2010.admissible X x A),
          LoeffenRenaud2010.strategyValue X q x S K A := by
      rw [← hv x hx]
      apply le_iSup_of_le (D x)
      exact le_iSup_of_le (hadm x hx) le_rfl
    exact hb.trans (le_max_right _ _)
