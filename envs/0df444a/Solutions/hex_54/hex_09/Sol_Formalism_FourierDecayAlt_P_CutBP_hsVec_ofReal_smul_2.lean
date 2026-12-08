-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.hsVec_ofReal_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:31:45.499244+00:00
-- url     : https://prove2.me/submissions/9614f5ec-f06c-49ec-b5bf-be117ae089c4

import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Definitions.hex_4b.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDomCutInt
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_98.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdBetaLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (c : ℝ) (X : Wq →L[ℂ] Wp) :
    B.hsVec ((c : ℂ) • X) = (c : ℂ) • B.hsVec X := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
