-- Prove2me | solution 1 for CVQKD.Discrete.integrable_scalar_score
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:44.021902+00:00
-- url     : https://prove2.me/submissions/26d3ee6a-f0df-479f-a3ec-23f726607728

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Theorems.hex_87.hex_3f.Thm_CVQKD_Discrete_scoreEffect_integrable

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
    (v : Mode) : Integrable (fun x : ℂ => Real.exp (-s * opticalScore h a x y) / Real.pi *
      ‖inner ℂ (oneModeCoherent x) v‖ ^ 2) := by
    apply (scoreEffect_integrable hs hh a y v v).re.congr
    filter_upwards with x
    dsimp
    rw [mul_assoc, ← inner_conj_symm v (oneModeCoherent x), Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
