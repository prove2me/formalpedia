-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_isBlockAlternating_c160a44f29ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:26:26.001476+00:00
-- url     : https://prove2.me/submissions/1417a3bc-386b-4311-837f-a5be201f2baa

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_4f.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PDelDividesDeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (hAnti : DegAntisym.Statement) (hEval : DegPolyEval.Statement)
    (d : IndexData) : RestTerms.IsBlockAlternating d.f d.N (degPoly d) := by
  intro w
  apply MvPolynomial.funext
  intro u
  have h := hAnti d w u
  rw [← hEval, ← hEval] at h
  rw [RestTerms.blockPermute, eval_rename, smul_eval]
  exact h
end GroundTheory.Heights₂.Heights.TheoremB
