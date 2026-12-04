-- Prove2me | solution 1 for GlobalTheory.SplitLift.conj_tt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:35:26.235318+00:00
-- url     : https://prove2.me/submissions/7f1ff483-d22d-4950-8310-ada9be8a08d7

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_19.hex_8d.Thm_GlobalTheory_SplitLift_conjAL_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.SplitLift
theorem _root_.solution (δ : L) (hδ : IsCMField.complexConj L δ = -δ) : conjAL L (tt δ) = -tt δ := by
  rw [tt, conjAL_tmul, hδ, TensorProduct.neg_tmul]
end GlobalTheory.SplitLift
