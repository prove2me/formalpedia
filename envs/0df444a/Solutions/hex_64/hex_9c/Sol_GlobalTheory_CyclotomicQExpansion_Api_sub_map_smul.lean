-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.Api.sub_map_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:40:37.192475+00:00
-- url     : https://prove2.me/submissions/35514881-7477-4f10-b680-bdbc0b2aba39

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Theorems.hex_28.hex_0f.Thm_GlobalTheory_CyclotomicQExpansion_Api_cm_smul
import Theorems.hex_20.hex_6c.Thm_GlobalTheory_CyclotomicQExpansion_Api_scale_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] coeff_cm coeff_qD
omit [Algebra ℚ Ω]
namespace GlobalTheory.CyclotomicQExpansion.Api
theorem _root_.solution (a b d : ℚ) (t : Ω) (φ : HahnSeries ℚ Ω) : sub ε a b d (t • φ) = t • sub ε a b d φ := by
  simp only [sub, cm_smul, scale_smul]
end GlobalTheory.CyclotomicQExpansion.Api
