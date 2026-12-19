-- Prove2me | solution 1 for CVQKD.Discrete.scalar_score_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:40:23.956363+00:00
-- url     : https://prove2.me/submissions/41e6e8ee-b09e-4305-9803-bf8996c8bc8c

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Theorems.hex_78.hex_1f.Thm_CVQKD_Discrete_integrable_scalar_score
import Theorems.hex_97.hex_7c.Thm_CVQKD_Discrete_single_mode_score_iff

noncomputable section

/-! Spectator extension of the optical row inequality. Finite partial sums over
an arbitrary Hilbert basis avoid a separability assumption on the spectator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {m : ℕ}

theorem solution {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c)
    (hL : ‖(phasedMap s h a y q L).comp (scoreFactor m s h a y)‖ ^ 2 ≤ c) (v : Mode) :
    ∑ i, scoreWeight s h a (q i) y * mass (inner ℂ (sampleKet L i) v) ≤
      ENNReal.ofReal c * ∫⁻ x : ℂ, (piWeight * scoreWeight s h a x y) *
        mass (inner ℂ (oneModeCoherent x) v) := by
  have he := ENNReal.ofReal_le_ofReal ((single_mode_score_iff hs hh a y q L hc).mpr hL v)
  have hi := integrable_scalar_score hs hh a y v
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_mul hc,
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => by
      dsimp; positivity))] at he
  simp only [scoreWeight, mass, sampleKet_inner, piWeight]
  simp only [div_eq_inv_mul, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (show 0 ≤ Real.pi⁻¹ by positivity),
    ENNReal.ofReal_mul (mul_nonneg (show 0 ≤ Real.pi⁻¹ by positivity) (Real.exp_pos _).le)] at he
  exact he
