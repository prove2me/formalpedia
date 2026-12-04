-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.W1_iff_fiveSet_or_fiveSet_conjPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:48.962702+00:00
-- url     : https://prove2.me/submissions/593efb33-b5c7-4373-92d5-66f3f978b96e

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
import Theorems.hex_a6.hex_ef.Thm_Formalism_DivisionValues_ValuationRepresentative_conjPl_conjPl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs}
  {fc : DefSub A → DefFace Bs}
namespace GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample
theorem _root_.solution (X : CxData A) (cr : Crd A fc) (N : IndefNum Bs) (w : HeightOneSpectrum (𝓞 K)) :
    X.W1 cr N w ↔ FiveSet X cr N w ∨ FiveSet X cr N (conjPl w) := by
  unfold CxData.W1 FiveSet
  rw [ValuationRepresentative.conjPl_conjPl]
  constructor
  · rintro ⟨j, h | h | h | h | h | h⟩
    · exact Or.inl ⟨j, Or.inl h⟩
    · exact Or.inl ⟨j, Or.inr (Or.inl h)⟩
    · exact Or.inl ⟨j, Or.inr (Or.inr (Or.inl h))⟩
    · exact Or.inr ⟨j, Or.inr (Or.inr (Or.inl h))⟩
    · exact Or.inl ⟨j, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact Or.inl ⟨j, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  · rintro (⟨j, h⟩ | ⟨j, h⟩) <;> exact ⟨j, by tauto⟩
end GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample
