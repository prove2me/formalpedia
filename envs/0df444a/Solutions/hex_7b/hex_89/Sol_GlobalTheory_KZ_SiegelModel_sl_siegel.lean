-- Prove2me | solution 1 for GlobalTheory.KZ.SiegelModel.sl_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:49.711614+00:00
-- url     : https://prove2.me/submissions/7aa6b1c4-603b-478f-8b73-a95e30c7e241

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Theorems.hex_27.hex_17.Thm_GlobalTheory_KZ_SiegelModel_germ_eq_of_eqOn
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_KZ_SiegelModel_sgC_coe
import Theorems.hex_e0.hex_a1.Thm_GlobalTheory_KZ_SiegelModel_siegel_eq
import Theorems.hex_fc.hex_f9.Thm_GlobalTheory_KZ_SiegelModel_mob_ofSL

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
theorem _root_.solution {c : ℕ} {x : Fin 2 → ℚ} (γ : SL(2, ℤ))
    (hmem : T.an (siegel T c x) = ((sgC c x : ℂ → ℂ) : Mero))
    (hγ : ∀ τ : ℍ, sg c x (γ • τ) = sg c (act x γ) τ) :
    T.sl (ofSL γ) (siegel T c x) = siegel T c (act x γ) := by
  refine (siegel_eq T ?_).symm
  rw [T.an_sl _ _ _ hmem]
  refine germ_eq_of_eqOn fun z hz => ?_
  have e1 : mob (ofSL γ) z = ((γ • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) := mob_ofSL γ ⟨z, hz⟩
  have e2 : sgC c (act x γ) z = sg c (act x γ) ⟨z, hz⟩ := sgC_coe c (act x γ) ⟨z, hz⟩
  show sgC c x (mob (ofSL γ) z) = sgC c (act x γ) z
  rw [e1, sgC_coe, hγ, e2]
end GlobalTheory.KZ.SiegelModel
