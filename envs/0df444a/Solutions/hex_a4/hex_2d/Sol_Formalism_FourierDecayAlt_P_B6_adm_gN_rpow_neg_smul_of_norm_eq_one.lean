-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B6.adm_gN_rpow_neg_smul_of_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T16:06:07.635176+00:00
-- url     : https://prove2.me/submissions/d11892e1-95d9-46cd-a50b-946a913e1517

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Theorems.hex_a6.hex_85.Thm_Formalism_FourierDecayAlt_P_B6_gN_pos
import Theorems.hex_81.hex_52.Thm_Formalism_FourierDecayAlt_P_B6_gN_continuous
import Theorems.hex_a9.hex_2d.Thm_Formalism_FourierDecayAlt_P_B6_scaled_operator_norm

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
theorem _root_.solution (T : Wq →L[ℂ] Wp) (hT : ‖T‖ = 1) :
    admitted α 1 (fun g : Mat k r => ((gN g ^ (-α) : ℝ) : ℂ) • T) := by
  refine ⟨?_, fun g hg => ?_⟩
  · have h1 : ContinuousOn (fun g : Mat k r => gN g ^ (-α)) (GV k r) :=
      gN_continuous.continuousOn.rpow_const (fun g hg => Or.inl (gN_pos hg).ne')
    exact (Complex.continuous_ofReal.comp_continuousOn h1).smul continuousOn_const
  · rw [scaled_operator_norm T hT, ← Real.rpow_add (gN_pos hg)]
    simp
end Formalism.FourierDecayAlt.P.B6
