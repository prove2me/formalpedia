-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_discounted_deficit_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:51:58.442264+00:00
-- url     : https://prove2.me/submissions/fe3b1208-73bc-4690-9c02-ba8c0776cce9

import Theorems.hex_29.hex_e5.Thm_LoeffenRenaud2010_Bridges_discounted_deficit_pathwise_envelope
import Theorems.hex_0a.hex_5d.Thm_LoeffenRenaud2010_Bridges_deficit_bounded_by_actual_ruin_jump
import Theorems.hex_9d.hex_68.Thm_AvramDividend_Classical_avram_wave4_04a_actual_levy_jumpmark_joint_measurable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x a : ℝ) (ha : 0 ≤ a) (D : ℝ≥0 → Ω → ℝ)
    (hD : LoeffenRenaud2010.admissible X x D)
    (w : Ω) (B : ℝ≥0∞)
    (hB : let j := fun t : ℝ≥0 => X.X t w - Function.leftLim (fun s => X.X s w) t
      B = ∫⁻ p, ((Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2) *
          ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ)))
        ∂((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ j s ≠ 0}).map (fun s => (s,j s))))
    (hfin : B ≠ ⊤)
    (hneg : ruinTime X x D w ≠ ⊤ → LoeffenRenaud2010.terminalSurplus X x D w ≤ 0)
    (hzero : ruinTime X x D w = 0 → LoeffenRenaud2010.terminalSurplus X x D w = 0) :
    ‖LoeffenRenaud2010.discountedTerminal X (2*a) x 0 1 D w‖ ≤
      (if ruinTime X x D w = ⊤ then 0 else
        Real.exp (-a * (ruinTime X x D w).toReal)) * (1+B.toReal) := by
  let τ := ruinTime X x D w
  have H (t : ℝ≥0) (ht : 0 < t) (hτ : τ = (t : ℝ≥0∞)) :
      Real.exp (-(2*a) * (t : ℝ)) * (-LoeffenRenaud2010.terminalSurplus X x D w) ≤
        Real.exp (-a * (t : ℝ)) * (1 + B.toReal) := by
    let j (s : ℝ≥0) := X.X s w - Function.leftLim (fun u => X.X u w) s
    have hj : Measurable j :=
      (AvramDividend.Classical.avram_wave4_04a_actual_levy_jumpmark_joint_measurable X).comp
        (measurable_id.prodMk measurable_const)
    have hd := LoeffenRenaud2010.Bridges.deficit_bounded_by_actual_ruin_jump X x D hD w t ht hτ.symm
    apply LoeffenRenaud2010.Bridges.discounted_deficit_pathwise_envelope j hj a ha t ht _ _ _ B hB hfin
    · exact neg_nonneg.mpr (hneg (by simpa [τ,hτ]))
    · simpa only [j,neg_sub] using hd
  change ‖LoeffenRenaud2010.discountedTerminal X (2*a) x 0 1 D w‖ ≤
    (if τ = ⊤ then 0 else Real.exp (-a * τ.toReal)) * (1+B.toReal)
  cases hτ : τ using ENNReal.recTopCoe with
  | top => simp [LoeffenRenaud2010.discountedTerminal, show ruinTime X x D w = ⊤ from hτ]
  | coe t =>
      have hr : ruinTime X x D w = (t : ℝ≥0∞) := hτ
      by_cases ht : 0 < t
      · have hn := hneg (by simp [hr])
        simpa [LoeffenRenaud2010.discountedTerminal, hr, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _), abs_of_nonpos hn] using H t ht hτ
      · have hz : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
        simp [LoeffenRenaud2010.discountedTerminal, hr,hz,hzero (by simpa [hz] using hr)]; positivity
