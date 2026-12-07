-- Prove2me | solution 2 for GlobalTheory.HostModel.hypDatum_EF_inr_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:55.414645+00:00
-- url     : https://prove2.me/submissions/cd9b8ba9-73f7-4a6c-a5a8-eb96be269310

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_18.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_TrFormBaseChangeNondegenerate
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HostModel
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Module
open scoped TensorProduct Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ConjDual
theorem solution (H : Host E) (f : ConjDual H) (y : 𝓞 E) :
    (hypDatum H).EF (0, f) (y, 0) = toDual H f y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
