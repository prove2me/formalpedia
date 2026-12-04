-- Prove2me | solution 1 for GlobalTheory.SplitLift.conj_Ep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:49:00.453704+00:00
-- url     : https://prove2.me/submissions/2ef0c119-b22d-4553-befb-254407232dcc

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_30.hex_e6.Thm_P2M_GlobalTheory_SplitLift_conj__s_8b40278fe178
import Theorems.hex_6b.hex_7b.Thm_GlobalTheory_SplitLift_conj_tt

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
theorem _root_.solution (s : SplitPlace L) (δ : L) (hδ : IsCMField.complexConj L δ = -δ) :
    conjAL L (Ep s δ) = Em s δ := by
  rw [Ep, Em, map_add, map_mul, conj_ιs, conj_ιs, conj_tt δ hδ]; ring
end GlobalTheory.SplitLift
