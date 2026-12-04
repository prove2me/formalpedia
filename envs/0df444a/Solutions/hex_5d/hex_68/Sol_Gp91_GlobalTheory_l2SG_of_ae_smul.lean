-- Prove2me | solution 1 for Gp91.GlobalTheory.l2SG_of_ae_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:10:00.298491+00:00
-- url     : https://prove2.me/submissions/c3d3e81e-324c-405c-91bd-7349077bc1bb

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_6a.hex_9c.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapDimensionFormulaStatement
import Definitions.hex_c0.hex_6e.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_ExistsKTypeNonzeroBessel
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_8f.hex_f4.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_GapCoefficientDerivativeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory
namespace Gp91.GlobalTheory
theorem _root_.solution {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    (νq : Measure (Formalism.QuantumDeterminants.Mt k r)) (F G : Mx k r → Wp) (c : ℝ)
    (h : ∀ᵐ x ∂νq, F (Matrix.of x) = (c : ℂ) • G (Matrix.of x)) :
    PI.BesselPeriodGGP.l2SG νq F = ENNReal.ofReal (c ^ 2) * PI.BesselPeriodGGP.l2SG νq G := by
  unfold PI.BesselPeriodGGP.l2SG
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx, nnnorm_smul, ENNReal.coe_mul, mul_pow]
  congr 1
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg c), ← Real.norm_eq_abs, ← Complex.norm_real,
    ofReal_norm_eq_enorm]
  rfl
end Gp91.GlobalTheory
