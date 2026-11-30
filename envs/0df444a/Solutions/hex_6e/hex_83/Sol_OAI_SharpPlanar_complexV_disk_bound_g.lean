-- Prove2me | solution 1 for OAI.SharpPlanar.complexV_disk_bound_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T23:18:23.236205+00:00
-- url     : https://prove2.me/submissions/7edc4f7f-5440-4813-bcf3-71e9d0704f9a

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Theorems.hex_f1.hex_80.Thm_OAI_SharpPlanar_atom_phase_norm_g
import Theorems.hex_41.hex_65.Thm_OAI_SharpPlanar_disk_phase_bound_g
import Theorems.hex_b7.hex_3b.Thm_OAI_SharpPlanar_positive_coeff_mass_le_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Cardinal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Gaussian cardinal functions for planar packing

The cardinal family and Fourier kernel follow the construction in
*A sharp Fourier certificate for planar circle packing* (OpenAI, 2026).
-/

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar
open MeasureTheory Set


lemma complexV_disk_bound_g_oai {j n : ℕ} (hj : j < 6) (hn : n ≤ 100) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    ‖complexV n j t‖ ≤ 250*Real.exp (100*Real.pi/6) := by
  have hs : ‖∑ l ∈ Finset.Icc (j+1) 6,
      Pcoeff l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)‖ ≤ 10 := by
    calc
      _ ≤ ∑ l ∈ Finset.Icc (j+1) 6, ‖Pcoeff l*Complex.exp (Complex.I*Real.pi*(l:ℂ)/6*n)‖ := norm_sum_le _ _
      _ = ∑ l ∈ Finset.Icc (j+1) 6, ‖Pcoeff l‖ := by simp only [norm_mul,atom_phase_norm_g,mul_one]
      _ ≤ 10 := positive_coeff_mass_le_g j
  unfold complexV
  simp only [norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  calc
    _ ≤ 2*Real.pi*Real.exp (100*Real.pi/6)*10 := by
      gcongr
      exact disk_phase_bound_g hj hn ht
    _ ≤ _ := by
      have := Real.pi_lt_d2
      have := Real.exp_pos (100*Real.pi/6)
      nlinarith

end SharpPlanar

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.complexV_disk_bound_g_oai := @OAI.SharpPlanar.complexV_disk_bound_g_oai
