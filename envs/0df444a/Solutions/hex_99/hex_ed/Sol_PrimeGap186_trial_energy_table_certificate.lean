-- Prove2me | solution 1 for PrimeGap186.trial_energy_table_certificate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:41:22.076485+00:00
-- url     : https://prove2.me/submissions/f6c60537-1589-47f2-ad2c-1642aebe8c55
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_49.hex_b3.Thm_PrimeGap186_trial_energy_convolution
import Theorems.hex_3e.hex_1e.Thm_PrimeGap186_trial_two_delay_cells
import Theorems.hex_d4.hex_46.Thm_PrimeGap186_trial_fragment_density_on_mesh
import Theorems.hex_e5.hex_3d.Thm_PrimeGap186_trial_logarithmic_moment_bounds
open PrimeGap186 MeasureTheory
set_option maxHeartbeats 1800000 in
theorem solution :
    let W := fun (k : ℕ) (j : Fin 98264) =>
      if j.val < k then (trialPhysicalMeasure {x | trialCellIndex x = j.val}).toReal else
      (trialPhysicalMeasure {x : FiniteMeasure ℝ | trialCellIndex x = j.val ∧
        (x : Measure ℝ) (Set.Ioi ((k : ℝ) * (trialMesh : ℝ))) = 0}).toReal
    let r := fun j : Fin 40 → Fin 98264 => ∑ i, (j i).val
    let K := fun t : ℕ => if t ≤ 89196 then 68225 else if t ≤ 95598 then 49152 else 46580
    let H := fun j : Fin 40 → Fin 98264 =>
      (∏ i : Fin 40, (trialProfileValue (j i).val : ℝ)) *
        ∑ s : Fin 11,
          (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
            (((r j : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
          angularMonomial (trialAngularSignature s) (fun i => (trialCellMidpoint (j i).val : ℝ))
    let F := fun w : ℕ → Fin 98264 → ℝ =>
      (∑ j : Fin 40 → Fin 98264 with r j ≤ 98263,
        (∏ i, w (K (r j)) (j i)) * (H j)^2)
    ∃ L U : ℕ → Fin 98264 → ℝ,
      (∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ j,
         0 ≤ L k j ∧ L k j ≤ W k j ∧ W k j ≤ U k j) ∧
      (23685317816 : ℝ) / (10 : ℝ) ^ 24 * trialPhysicalNormalizer ≤ F L ∧
      F U ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 * trialPhysicalNormalizer := by
  intro W r K H F
  obtain ⟨L,U,hm,hl,hu⟩ := trial_logarithmic_moment_bounds
  refine ⟨L,U,?_,?_,?_⟩
  · intro k hk j
    obtain ⟨ρ,hb,hd,hw⟩ := trial_fragment_density_on_mesh k hk
    have e := hw j
    rw [trial_two_delay_cells k hk ρ hb hd j] at e
    rw [show W k j = _ from e]
    exact hm k hk j
  · exact le_trans hl (trial_energy_convolution 40 L).symm.le
  · exact le_trans (trial_energy_convolution 40 U).le hu
