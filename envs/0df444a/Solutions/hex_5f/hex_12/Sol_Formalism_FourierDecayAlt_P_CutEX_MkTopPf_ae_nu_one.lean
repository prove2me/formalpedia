-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEX.MkTopPf.ae_nu_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:42:23.176302+00:00
-- url     : https://prove2.me/submissions/c3ac9866-341a-49a0-af40-d7e826b15613

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_36.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpNormPiLe
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Definitions.hex_06.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkCpt
import Definitions.hex_c7.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMK2
import Definitions.hex_42.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopKr
import Definitions.hex_2e.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMKTop
import Definitions.hex_da.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTop
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX Formalism.FourierDecayAlt.P.CutEX.MkTopPf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutEX.MkTopPf
theorem _root_.solution {k : ℕ} : ∀ᵐ x ∂(D.muN k 0), (Matrix.of x : B.Mat k 0) = 1 := by
  show ∀ᵐ x ∂(Measure.dirac (Matrix.of.symm (1 : B.Mat k 0))), (Matrix.of x : B.Mat k 0) = 1
  rw [ae_dirac_eq]
  exact Filter.eventually_pure.2 (Equiv.apply_symm_apply _ _)
end Formalism.FourierDecayAlt.P.CutEX.MkTopPf
