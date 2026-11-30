-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.TwistedTransfer.cj_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:40:09.915602+00:00
-- url     : https://prove2.me/submissions/0b2864a5-e0e4-4709-b1ce-94a75d0cccd4

import Definitions.hex_27.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteMatrixTwoEntries
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_45.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMemMatrixAlgebra
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix
open Formalism Formalism.FourierDecayAlt
end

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
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Fintype S] [DecidableEq S]
variable {f fi : A}
theorem _root_.solution (h : fi * f = 1) {z : SlopeTestRemainingChoices S A} (hz : Commute (io f) z) : cj f fi z = z  := by
  unfold Formalism.FourierDecayAlt.P5.TwistedTransfer.cj
  have e : Wd.io fi * Wd.io f = (1 : SlopeTestRemainingChoices S A) := by
    unfold Wd.io
    rw [← map_mul, h, map_one]
  rw [mul_assoc, ← hz.eq, ← mul_assoc, e, one_mul]

