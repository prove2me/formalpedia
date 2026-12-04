-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSH.cutSH_sliceFamGood_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:31:35.922396+00:00
-- url     : https://prove2.me/submissions/9e8dcf0e-39be-4f86-9098-f03b9e213110

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtGV
import Definitions.hex_2b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGCkExt
import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
import Definitions.hex_05.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastVCastV
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Definitions.hex_3f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGAsm
import Theorems.hex_de.hex_c9.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_sliceFamGood_of
import Theorems.hex_56.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_point_mem_unitary_group
import Theorems.hex_1d.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_ckExt_proof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH
theorem solution (hGf : SFG.GfStep) (hRP : SFG.RadProper) (hPS : SFG.ParamSmooth)
    (hPt : SFG.PtSmooth) : SliceFamGood := by
  exact Formalism.FourierDecayAlt.P.CutSH.SFG.sliceFamGood_of (hGf) (hRP) (hPS) (hPt) (Formalism.FourierDecayAlt.P.CutSH.SFG.point_mem_unitary_group) (Formalism.FourierDecayAlt.P.CutSH.SFG.ckExt_proof)
