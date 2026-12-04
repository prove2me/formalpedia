-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSH.SFG.RP.rc_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:16:29.528424+00:00
-- url     : https://prove2.me/submissions/82153ded-b244-436a-a915-f6798e8394d1

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_ae.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGRadProper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG Formalism.FourierDecayAlt.P.CutSH.SFG.RP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBH
variable {k ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.CutSH.SFG.RP
theorem _root_.solution (x : U.RC k 1 ρ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ v, ‖cy x v‖ ≤ M) (hd : |dy x| ≤ M) : ‖x‖ ≤ M := by
  have h1 : ‖x.1‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM).2 fun v => (pi_norm_le_iff_of_nonneg hM).2 fun i => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact hc v
  have h2 : ‖x.2.1‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM).2 fun p => ?_
    exact absurd p.2 (by have := p.1.1.2; have := p.1.2.2; omega)
  have h3 : ‖x.2.2‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM).2 fun i => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [Real.norm_eq_abs]
    exact hd
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le h1 (max_le h2 h3)
end Formalism.FourierDecayAlt.P.CutSH.SFG.RP
