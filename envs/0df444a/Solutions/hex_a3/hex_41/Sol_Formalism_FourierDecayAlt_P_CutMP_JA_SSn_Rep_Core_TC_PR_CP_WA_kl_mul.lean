-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA.kl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:48:32.232611+00:00
-- url     : https://prove2.me/submissions/460f7a4b-1e67-47f0-be86-d7d33e9389ad

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_16.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPWordAsm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA
theorem _root_.solution {Z Z' : Q.Mx k r} (h : Kl Z) (h' : Kl Z') : Kl (Z * Z') := by
  intro a
  obtain ⟨a1, a2, a3, a4⟩ := h a
  obtain ⟨b1, b2, b3, b4⟩ := h' a
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, b1, Matrix.mulVec_zero]
  · rw [← Matrix.mulVec_mulVec, b2, Matrix.mulVec_zero]
  · rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, a3, Matrix.mulVec_zero]
  · rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, a4, Matrix.mulVec_zero]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA
