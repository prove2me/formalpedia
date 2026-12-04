-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA.kl_of_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:58:21.587718+00:00
-- url     : https://prove2.me/submissions/3d78d4f3-30b4-4e64-be90-e78146c8743b

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_16.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPWordAsm
import Theorems.hex_23.hex_e6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_skew_ct
import Theorems.hex_e1.hex_6c.Thm_Formalism_FourierDecayAlt_P_B2x3_hpk_e
import Theorems.hex_45.hex_e5.Thm_Formalism_FourierDecayAlt_P_B2x3_hpk_es
import Theorems.hex_d7.hex_77.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_e
import Theorems.hex_dc.hex_37.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_es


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
theorem _root_.solution {X : Q.Mx k r} (hX : Q.inLieLev k r (Fin.last r) X) : Kl X := by
  intro a
  have ha : a.val < (Fin.last r).val := a.isLt
  obtain ⟨h1, h2⟩ := hX.2 a ha
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [skew_ct hX.1, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Qx8.hpk_e, ← Matrix.mulVec_mulVec, h2,
      Matrix.mulVec_zero, neg_zero]
  · rw [skew_ct hX.1, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Qx8.hpk_es, ← Matrix.mulVec_mulVec, h1,
      Matrix.mulVec_zero, neg_zero]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA
