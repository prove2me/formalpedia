-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.CutSE.hsVec_smul_rd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:19:23.700821+00:00
-- url     : https://prove2.me/submissions/28bf7914-2b61-43e3-be60-01ea966af106

import Definitions.hex_b6.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERD
import Definitions.hex_b3.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
theorem solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (c : ℂ) (A : Wq →L[ℂ] Wp) :
    B.hsVec (c • A) = c • B.hsVec A := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
