-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceScaleOriginFromAsymptoticSlopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:22:05.639474+00:00
-- url     : https://prove2.me/submissions/9c48e1ee-78ae-4cc6-a0a5-8885e3a05a51

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_eb.hex_4c.Thm_Kyprianou_Ch08_StageB_laplaceScaleAbelianOriginV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Topology
open Kyprianou.Ch09.B1

/-- The BV drift is recovered from W(0) by the scaled Laplace transform.
This uses the Chapter 9 scale predicate directly and does not require
identifying the source jump measure with another triplet representation. -/
theorem solution (ψ : ℝ → ℝ) (q d : ℝ) (W : ℝ → ℝ)
    (hd : 0 < d) (hScale : IsScale ψ q W)
    (hMon : MonotoneOn W (Ici 0))
    (hSlope : Tendsto (fun θ => ψ θ / θ) atTop (𝓝 d)) :
    W 0 = 1 / d := by
  rcases hScale with ⟨hWneg, hWpos, hWc, hLap⟩
  have hMono : Monotone W := by
    intro u v huv
    by_cases hu : u < 0
    · rw [hWneg _ hu]
      by_cases hv : v < 0
      · simp [hWneg _ hv]
      · exact hWpos _ (le_of_not_gt hv)
    · exact hMon (le_of_not_gt hu) ((le_of_not_gt hu).trans huv) huv
  have hqLim : Tendsto (fun θ : ℝ => q / θ) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul q
  have hDlim : Tendsto (fun θ => (ψ θ - q) / θ) atTop (𝓝 d) := by
    simpa only [sub_div, sub_zero] using hSlope.sub hqLim
  have hDpos : ∀ᶠ θ in atTop, 0 < (ψ θ - q) / θ := hDlim.eventually (Ioi_mem_nhds hd)
  have hPos : ∀ᶠ θ in atTop, 0 < θ ∧ 0 < ψ θ - q := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hDpos] with θ hθ hD
    have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
    exact ⟨hθ0, (div_pos_iff_of_pos_right hθ0).mp hD⟩
  obtain ⟨b, hb, hDb⟩ := hPos.exists
  have hI (θ : ℝ) (hθ : 0 < θ) (hD : 0 < ψ θ - q) :
      IntegrableOn (fun x => Real.exp (-θ*x) * W x) (Ioi (0 : ℝ)) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x) * W x) = (ψ θ - q)⁻¹ := by
    obtain ⟨hInt, hEq⟩ := hLap θ hθ.le hD
    refine ⟨hInt.mono_set Ioi_subset_Ici_self, ?_⟩
    rw [← integral_Ici_eq_integral_Ioi, hEq]
  have hL := Kyprianou.Ch08.StageB.laplaceScaleAbelianOriginV1 W hMono.measurable
    (hWc 0 (by simp)) hWpos hMon b hb (hI b hb hDb).1
  have hR : Tendsto (fun θ => θ * (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x) * W x))
      atTop (𝓝 d⁻¹) := by
    apply (hDlim.inv₀ hd.ne').congr'
    filter_upwards [hPos] with θ hθ
    rw [(hI θ hθ.1 hθ.2).2, inv_div, div_eq_mul_inv]
  simpa only [one_div] using tendsto_nhds_unique hL hR
