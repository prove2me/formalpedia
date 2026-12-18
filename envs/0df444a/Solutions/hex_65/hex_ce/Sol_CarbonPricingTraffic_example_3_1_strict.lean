-- Prove2me | solution 1 for CarbonPricingTraffic.example_3_1_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:27:53.871688+00:00
-- url     : https://prove2.me/submissions/4119aed8-2a66-452e-9450-de53e845cb42

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_18.hex_cc.Thm_CarbonPricingTraffic_example_3_1_equilibrium_curve

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let g : Unit → N.Flow → N.Flow := fun _ x => x
    ∀ B : ℝ, 1 / 2 < B →
      (∀ x ∈ N.WE τ g (fun _ => max 1 (1 / (2 * B - 1))), Inst.totalExt g () x ≤ B) ∧
      N.StrictlyImplementable τ g (fun _ => B) := by
  intro N τ g B hB
  obtain ⟨hcurve, hval, -⟩ := example_3_1_equilibrium_curve
  set t := max 1 (1 / (2 * B - 1)) with htdef
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht2 : 1 / (2 * B - 1) ≤ t := le_max_right _ _
  have hpos : 0 < 2 * B - 1 := by linarith
  have htpos : 0 < t := by linarith
  have hbound : 1 / 2 + 1 / (2 * t ^ 2) ≤ B := by
    have h1 : 1 / (2 * t ^ 2) ≤ 1 / (2 * t) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h2 : 1 / (2 * t) ≤ (2 * B - 1) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hpos] at ht2
      nlinarith
    linarith
  have hall : ∀ x ∈ N.WE τ g (fun _ => t), Inst.totalExt g () x ≤ B := by
    intro x hx
    rw [(hcurve t ht1).2 x hx, hval t ht1]
    exact hbound
  refine ⟨hall, fun _ => by linarith, fun _ => t, fun _ => htpos.le,
    ⟨_, (hcurve t ht1).1, fun _ => hall _ (hcurve t ht1).1⟩, fun x hx _ => hall x hx⟩
