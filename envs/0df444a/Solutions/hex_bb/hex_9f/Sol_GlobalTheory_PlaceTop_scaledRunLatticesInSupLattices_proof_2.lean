-- Prove2me | solution 2 for GlobalTheory.PlaceTop.scaledRunLatticesInSupLattices_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:52:21.888872+00:00
-- url     : https://prove2.me/submissions/f01e7bd8-0961-438f-8a0e-71be19fa907a

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_09.hex_41.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProofStatement
import Definitions.hex_17.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_WeightNormalizerAndExponentsOfWeightSumStatement
import Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledThetaLatticeLeSupLatticeEveryWeightStatement
import Definitions.hex_9c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledShortLatticeLeOfShortGeneratorBoundStatement
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledRunLatticesInSupLatticesProof
import Theorems.hex_30.hex_97.Thm_GlobalTheory_PlaceTop_integralityCondition_of_addedPoints_secondNorm
import Theorems.hex_ff.hex_f8.Thm_GlobalTheory_PlaceTop_integralityCondition_algebraicPoints
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
open GlobalTheory GlobalTheory.PlaceTop
namespace GlobalTheory.PlaceTop
theorem _root_.solution : ScaledLatticesInSupLattices := by
  intro D T h hs j hj hinj EX ho p hp ka wL wF T₀ nP hF
  have H := integralityCondition_algebraicPoints D T h hs j hj hinj EX ho p hp ka wL wF T₀ nP hF
  exact ⟨H, fun n => integralityCondition_of_addedPoints_secondNorm n _ _ _ _ ka wL wF H⟩
end GlobalTheory.PlaceTop
