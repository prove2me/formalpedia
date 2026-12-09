-- Prove2me | solution 1 for GlobalTheory.T.exists_int_multiple_of_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:42:48.863796+00:00
-- url     : https://prove2.me/submissions/5fb5d2cf-e4e8-4af9-993a-de3557a56a99

import Mathlib
import Definitions.hex_7a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMultipleOfInteger
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_42.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMultipleOfIntegerStatement
import Theorems.hex_5d.hex_5b.Thm_GlobalTheory_algInt_dvd_nonzero_intCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (u : 𝓞 E), u ≠ 0 → ∃ c : ℤ, c ≠ 0 ∧ u ∣ (c : 𝓞 E) := by
  first | exact @GlobalTheory.algInt_dvd_nonzero_intCast | exact GlobalTheory.algInt_dvd_nonzero_intCast | (intros; apply GlobalTheory.algInt_dvd_nonzero_intCast <;> assumption)
end _root_.GlobalTheory.T
