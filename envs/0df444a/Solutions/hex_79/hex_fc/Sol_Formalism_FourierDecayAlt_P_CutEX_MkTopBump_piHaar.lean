-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEX.MkTopBump.piHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:23:02.192374+00:00
-- url     : https://prove2.me/submissions/3bb02042-5940-48f1-bb9c-19149a33adcd

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Definitions.hex_15.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopBump
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX Formalism.FourierDecayAlt.P.CutEX.MkTopBump
attribute [local instance] Formalism.FourierDecayAlt.P.CutEX.MkTopBump.bsS
attribute [local instance] Formalism.FourierDecayAlt.P.CutEX.MkTopBump.bsRC
namespace Formalism.FourierDecayAlt.P.CutEX.MkTopBump
theorem _root_.solution {n p : ℕ} : (volume : Measure (Fin n → Fin p → ℂ)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure (fun _ => volume)
end Formalism.FourierDecayAlt.P.CutEX.MkTopBump
