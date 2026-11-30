-- Prove2me | solution 1 for GlobalTheory.KZ.SiegelModel.sg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:02:02.756698+00:00
-- url     : https://prove2.me/submissions/0bd9ffee-c052-4b15-bbc7-b729658aa457

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Theorems.hex_d1.hex_dd.Thm_GlobalTheory_Sieg_Model_ee_eq_one
import Theorems.hex_eb.hex_1d.Thm_GlobalTheory_Sieg_Model_ne_one_of_not_int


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
    (hx : ¬ (x 0 ∈ Set.range ((↑) : ℤ → ℚ) ∧ x 1 ∈ Set.range ((↑) : ℤ → ℚ))) (τ : ℍ) : sg 1 x τ = 1 := by
  have ht : ee (pt x τ) ≠ 1 := by
    intro h1
    obtain ⟨h0, n, hn⟩ := ee_eq_one (a := x 0) (b := x 1) τ h1
    exact hx ⟨⟨0, by rw [h0]; simp⟩, ⟨n, hn⟩⟩
  have hne : (1 : ℂ) - ee (pt x τ) ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  have hfac : ∀ m : ℕ, cthFac 1 (ee τ) (ee (pt x τ)) (m + 1) = 1 := by
    intro m
    obtain ⟨h1, h2⟩ := ne_one_of_not_int hx τ (m + 1)
    simp only [cthFac, one_pow, pow_one]
    exact div_self (mul_ne_zero h1 h2)
  simp [sg, cth, hfac, hne]
end GlobalTheory.KZ.SiegelModel
