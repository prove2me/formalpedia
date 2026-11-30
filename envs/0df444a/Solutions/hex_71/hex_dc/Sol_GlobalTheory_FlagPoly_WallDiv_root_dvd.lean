-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.root_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:48:07.129495+00:00
-- url     : https://prove2.me/submissions/3be9ef0b-201e-416e-9b4a-f00d7c52f68b

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_8c.hex_d7.Thm_GlobalTheory_FlagPoly_WallDiv_sub_dvd_of_anti
import Theorems.hex_5c.hex_33.Thm_GlobalTheory_FlagPoly_WallDiv_anti_of_same_block
import Theorems.hex_d7.hex_3b.Thm_GlobalTheory_FlagPoly_WallDiv_update_comp_swapAt
import Theorems.hex_eb.hex_21.Thm_GlobalTheory_X_sub_X_dvd_of_vanish_on_open_hyperplane


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution {j : ℕ} {P : Pol ι N} (hP : AntiL j P)
    (hU : ∀ (τ : ι) (a b : Fin N), (a : ℕ) < j → j ≤ (b : ℕ) → ∃ U : Set (ι → Fin N → ℝ), IsOpen U ∧
      (∃ x ∈ U, x τ a = x τ b) ∧ ∀ x ∈ U, x τ a = x τ b → ev x P = 0)
    (τ : ι) (a b : Fin N) (hab : a < b) : (X (τ, a) - X (τ, b) : Pol ι N) ∣ P := by
  have hne : (τ, a) ≠ (τ, b) := by simp [hab.ne]
  by_cases h : (a : ℕ) < j ∧ j ≤ (b : ℕ)
  · obtain ⟨U, hUo, ⟨x, hx, hxe⟩, hv⟩ := hU τ a b h.1 h.2
    refine GlobalTheory.X_sub_X_dvd_of_vanish_on_open_hyperplane _ _ _ P ((fun (y : ι × Fin N → ℝ) t i => y (t, i)) ⁻¹' U) hne
      (hUo.preimage (by fun_prop)) ⟨fun p => x p.1 p.2, hx, hxe⟩ ?_
    intro y hy hye
    exact hv _ hy hye
  · have hlt : (a : ℕ) < b := hab
    exact sub_dvd_of_anti hne _ (update_comp_swapAt τ a b) P
      (anti_of_same_block hP τ a (b - a - 1) b (by omega) h)
end GlobalTheory.FlagPoly.WallDiv
