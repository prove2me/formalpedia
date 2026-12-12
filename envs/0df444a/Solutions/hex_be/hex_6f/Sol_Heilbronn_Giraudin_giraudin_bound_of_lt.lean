-- Prove2me | solution 1 for Heilbronn.Giraudin.giraudin_bound_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-12T15:50:51.427107+00:00
-- url     : https://prove2.me/submissions/d736dc87-1b84-4672-82fd-f9ea4197f080

import Definitions.hex_ef.hex_f3.Def_HeilGiraudinConfiguration
import Definitions.hex_e6.hex_0e.Def_HeilGiraudinCardinality
import Definitions.hex_7a.hex_3d.Def_HeilInterpolation

namespace Heilbronn.Giraudin

set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

open Heilbronn.Interpolation OAI.Problem355 BigOSpeedrun.HeilbronnTriangle

end Heilbronn.Giraudin

open Heilbronn.Interpolation OAI.Problem355 BigOSpeedrun.HeilbronnTriangle Heilbronn.Giraudin in
theorem solution (η : ℚ) (hη : 0 ≤ η) (hηlim : η < 4 / 619517) :
    Bound η := by
  have hηR : 0 ≤ (η : ℝ) := by exact_mod_cast hη
  have hlim : (η : ℝ) < 4 / 619517 := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr hηlim
    simpa using hh
  have hmul : (η : ℝ) * 619517 < 4 := (lt_div_iff₀ (by norm_num)).mp hlim
  let γ : ℝ := 619515 * (η : ℝ) / (4 - 2 * (η : ℝ))
  have hden : 0 < 4 - 2 * (η : ℝ) := by linarith
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ₁ : γ < 1 := by
    dsimp [γ]
    apply (div_lt_iff₀ hden).2
    linarith
  have hprod : giraudinAlpha γ * (η : ℝ) = 2 * γ := by
    rw [giraudinAlpha_eq]
    have hne : (4 : ℝ) - 2 * (η : ℝ) ≠ 0 := ne_of_gt hden
    have hγdef : γ = 619515 * (η : ℝ) / (4 - 2 * (η : ℝ)) := rfl
    rw [hγdef]
    have hgoal : ((619515 : ℝ) / 2 + 619515 * (η : ℝ) / (4 - 2 * (η : ℝ))) * (η : ℝ) =
        2 * (619515 * (η : ℝ) / (4 - 2 * (η : ℝ))) := by
      field_simp
      ring
    linarith [hgoal]
  have hC : 0 ≤ 33 * (slabCountConstant / (21 / 64 : ℝ)^2) := by
    have hn := slabCountConstant_nonneg
    positivity
  obtain ⟨Rc, hconfig⟩ := exists_giraudin_configuration_for_large_prime hγ hγ₁ hC
  let R := max 5 Rc
  have hpc : (0 : ℝ) < giraudinPrimeConstant := by
    norm_num [giraudinPrimeConstant]
  have ha : 0 < (giraudinPrimeConstant : ℝ)^51620 / 2 := by positivity
  have hb : 0 < Real.sqrt (3 * 2^12 * (2 * (giraudinPrimeConstant : ℝ))^103240) := by
    apply Real.sqrt_pos.2
    positivity
  apply bound_of_giraudin_prime_configurations R
    ((giraudinPrimeConstant : ℝ)^51620 / 2)
    (Real.sqrt (3 * 2^12 * (2 * (giraudinPrimeConstant : ℝ))^103240)) ha hb hγ η hηR hprod
  intro r hr hprime
  have hrc : Rc ≤ r := le_trans (Nat.le_max_right 5 Rc) hr
  obtain ⟨b, q, hbprime, hqprime, hbl, hbu, hqlo, hqhi,
      P, hcard, hsquare, harea⟩ := hconfig r hrc hprime
  have hsize := sampleCount_fixed_factor_bounds (by omega) (by omega)
    hbl hbu (Nat.le_of_lt hqlo) hqhi
    (realSampleSize_ge_two hγ (by omega) (by omega) hbl hbu
      (Nat.le_of_lt hqlo) hqhi)
  refine ⟨P, ?_, ?_, hsquare, ?_⟩
  · simpa [hcard] using hsize.1
  · simpa [hcard] using hsize.2
  · simpa [hcard] using harea
