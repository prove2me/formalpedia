-- Prove2me | solution 1 for GlobalTheory.RealPar.HwGen.sameBlock_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:38:46.675325+00:00
-- url     : https://prove2.me/submissions/5c5867f9-44cc-42b2-b572-0e01a9b6f3e4

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.HwGen
variable {p q : ℕ}
namespace GlobalTheory.RealPar.HwGen
theorem _root_.solution {a b : Ix p q} (h : sameBlock a b) : a = b ∨ posC a b ∨ posC b a := by
  rcases a with a | a <;> rcases b with b | b
  · rcases lt_trichotomy a b with x | x | x
    · exact .inr (.inl x)
    · exact .inl (by rw [x])
    · exact .inr (.inr x)
  · exact h.elim
  · exact h.elim
  · rcases lt_trichotomy a b with x | x | x
    · exact .inr (.inl x)
    · exact .inl (by rw [x])
    · exact .inr (.inr x)
end GlobalTheory.RealPar.HwGen
