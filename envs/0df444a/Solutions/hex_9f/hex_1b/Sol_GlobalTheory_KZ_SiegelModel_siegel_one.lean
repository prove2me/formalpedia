-- Prove2me | solution 1 for GlobalTheory.KZ.SiegelModel.siegel_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:43.635648+00:00
-- url     : https://prove2.me/submissions/aaa4eeb7-f7e8-4f38-b705-dffed85201ce

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Theorems.hex_27.hex_17.Thm_GlobalTheory_KZ_SiegelModel_germ_eq_of_eqOn
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_KZ_SiegelModel_sgC_coe
import Theorems.hex_e0.hex_a1.Thm_GlobalTheory_KZ_SiegelModel_siegel_eq
import Theorems.hex_68.hex_d3.Thm_GlobalTheory_KZ_SiegelModel_sg_one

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
theorem _root_.solution {x : Fin 2 → ℚ}
    (hx : ¬ (x 0 ∈ Set.range ((↑) : ℤ → ℚ) ∧ x 1 ∈ Set.range ((↑) : ℤ → ℚ))) : siegel T 1 x = 1 := by
  refine siegel_eq T ?_
  rw [map_one, ← Filter.Germ.coe_one]
  refine germ_eq_of_eqOn fun z hz => ?_
  have e : sgC 1 x z = sg 1 x ⟨z, hz⟩ := sgC_coe 1 x ⟨z, hz⟩
  rw [Pi.one_apply, e, sg_one hx]
end GlobalTheory.KZ.SiegelModel
