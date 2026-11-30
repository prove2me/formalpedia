-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.one_le_gN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:23:16.62214+00:00
-- url     : https://prove2.me/submissions/fbbb4fad-59d0-4886-93b7-d06de9d651ff

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Theorems.hex_49.hex_0a.Thm_PI_ComplexConjugateDerivative_hpk_ne_zero
import Theorems.hex_af.hex_2e.Thm_PI_ComplexConjugateDerivative_gN_eq_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
open scoped Matrix.Norms.Frobenius
namespace PI.ComplexConjugateDerivative
theorem _root_.solution {g : B.Mat k r} (hg : g ∈ B.GV k r) : 1 ≤ B.gN g := by
  rw [gN_eq_frob]
  have hH : (0 : ℝ) < ‖Hpk k r‖ := norm_pos_iff.mpr hpk_ne_zero
  have h1 : gᴴ * Hpk k r * g = Hpk k r := hg
  have h2 : ‖Hpk k r‖ ≤ ‖g‖ * ‖Hpk k r‖ * ‖g‖ := by
    calc ‖Hpk k r‖ = ‖gᴴ * Hpk k r * g‖ := by rw [h1]
      _ ≤ ‖gᴴ * Hpk k r‖ * ‖g‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖gᴴ‖ * ‖Hpk k r‖ * ‖g‖ := by
          gcongr
          exact Matrix.frobenius_norm_mul _ _
      _ = ‖g‖ * ‖Hpk k r‖ * ‖g‖ := by rw [Matrix.frobenius_norm_conjTranspose]
  have h3 : 1 ≤ ‖g‖ * ‖g‖ := by nlinarith
  nlinarith [norm_nonneg g]
end PI.ComplexConjugateDerivative
