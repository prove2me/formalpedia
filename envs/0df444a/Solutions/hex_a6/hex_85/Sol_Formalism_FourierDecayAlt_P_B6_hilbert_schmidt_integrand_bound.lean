-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B6.hilbert_schmidt_integrand_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T16:50:39.919937+00:00
-- url     : https://prove2.me/submissions/37711164-08c0-42cf-920d-eb31170e046e

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Theorems.hex_f1.hex_af.Thm_Formalism_FourierDecayAlt_P_B6_sgs_eq
import Theorems.hex_cf.hex_63.Thm_Formalism_FourierDecayAlt_P_B6_hsInner_norm_le
import Theorems.hex_97.hex_9e.Thm_Formalism_FourierDecayAlt_P_B6_rho_eq
import Theorems.hex_22.hex_57.Thm_Formalism_FourierDecayAlt_P_B6_Sd_norm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
variable {D : RealPlaceData k r Wp Wq} {Ξ : Mat k r → NNReal} {α : ℝ}
namespace Formalism.FourierDecayAlt.P.B6
theorem _root_.solution (D : RealPlaceData k r Wp Wq) (A B : Mat k r → (Wq →L[ℂ] Wp)) {p : SS k r}
    (hp : D.inSS p) (g : Mat k r) :
    ‖hsInner (rho D p A g) (B g)‖ ≤ (Module.finrank ℂ Wq : ℝ) *
      (‖A ((Matrix.of p.1.2 * Matrix.of p.1.1 : Mat k r)⁻¹ * g * (Matrix.of p.2.2 * Matrix.of p.2.1))‖ * ‖B g‖) := by
  rw [rho_eq, ← sgs_eq, ← mul_assoc]
  refine (hsInner_norm_le _ _).trans ?_
  have := Sd_norm_le D hp (A (sgs p g))
  gcongr
end Formalism.FourierDecayAlt.P.B6
