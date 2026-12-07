-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.cjD_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:55:57.629822+00:00
-- url     : https://prove2.me/submissions/9133a747-9f45-4c58-8195-f4d5413c5208

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
theorem solution (c : ℂ) : cjD P (algebraMap ℂ (DQ P).R c) = algebraMap ℂ (DQ P).R (conj c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
