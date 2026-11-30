-- Prove2me | solution 1 for GlobalTheory.KZ.SiegelModel.siegel_zero_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:46.449182+00:00
-- url     : https://prove2.me/submissions/fe7dccf9-f56a-407f-aee6-474080640ef2

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Theorems.hex_27.hex_17.Thm_GlobalTheory_KZ_SiegelModel_germ_eq_of_eqOn
import Theorems.hex_e0.hex_a1.Thm_GlobalTheory_KZ_SiegelModel_siegel_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SiegelModel
open GlobalTheory.Sieg GlobalTheory.Sieg.Model
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (T : Tower Ω ε)
namespace GlobalTheory.KZ.SiegelModel
theorem _root_.solution {c : ℕ} : siegel T c 0 = 0 := by
  refine siegel_eq T (f := 0) ?_
  rw [map_zero, ← Filter.Germ.coe_zero]
  refine germ_eq_of_eqOn fun z _ => ?_
  simp [sgC, sg, cth, pt, ee]
end GlobalTheory.KZ.SiegelModel
