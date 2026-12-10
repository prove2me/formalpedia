-- Prove2me | solution 1 for GlobalTheory.UnipKill.exists_herm_mulVec_self_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:48:32.909487+00:00
-- url     : https://prove2.me/submissions/2ebb8cd5-82d7-4c6a-aaf4-506bdd1b9279

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_3a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonzeroHermOfSkew
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_HermModel_herm_add_right
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_HermModel_herm_smul_left
import Theorems.hex_ce.hex_f8.Thm_GlobalTheory_HermModel_herm_smul_right
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_a8.hex_0e.Thm_GlobalTheory_SelfCube_herm_add_left
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SelfCube_herm_add_right
import Theorems.hex_e4.hex_20.Thm_GlobalTheory_SelfCube_herm_smul_left
import Theorems.hex_88.hex_27.Thm_GlobalTheory_SplitGenus_herm_add_left
import Theorems.hex_8e.hex_19.Thm_GlobalTheory_UnRep_ReflStep_herm_smul_left
import Theorems.hex_00.hex_33.Thm_GlobalTheory_UnipKill_eq_zero_of_herm
import Theorems.hex_c3.hex_00.Thm_GlobalTheory_UnipKill_herm_add_left
import Theorems.hex_02.hex_a0.Thm_GlobalTheory_UnipKill_herm_add_right
import Theorems.hex_a0.hex_ec.Thm_GlobalTheory_UnipKill_herm_smul_left
import Theorems.hex_26.hex_30.Thm_GlobalTheory_UnipKill_herm_smul_right
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_25.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_eq_zero_of_herm
import Theorems.hex_3f.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_add_left
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_27.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_right
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill
namespace GlobalTheory.UnipKill
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
    (G : Matrix (Fin N) (Fin N) E) (κ : E), (∀ a b, cc (G a b) = G b a) → G.det ≠ 0 → cc κ = -κ →
    κ ≠ 0 → ∀ n : Matrix (Fin N) (Fin N) E, IsSkew G n → n ≠ 0 → ∃ x, herm G (n.mulVec x) x ≠ 0 := by
  intro E _ _ _ N G κ _ hdet hκ hκ0 n _ hn
  by_contra hcon
  push_neg at hcon
  have pol : ∀ x y, herm G (n.mulVec x) y + herm G (n.mulVec y) x = 0 := by
    intro x y
    have h := hcon (x + y)
    rw [Matrix.mulVec_add, herm_add_left, herm_add_right, herm_add_right, hcon x, hcon y] at h
    linear_combination h
  have key : ∀ x y, herm G (n.mulVec x) y = 0 := by
    intro x y
    have h1 := pol (κ • x) y
    rw [Matrix.mulVec_smul, herm_smul_left, herm_smul_right, hκ] at h1
    have h2 := pol x y
    have h3 : (2 * κ) * herm G (n.mulVec x) y = 0 := by linear_combination h1 + κ * h2
    have h4 : (2 * κ : E) ≠ 0 := mul_ne_zero two_ne_zero hκ0
    exact (mul_eq_zero.1 h3).resolve_left h4
  apply hn
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [Matrix.zero_mulVec]
  exact eq_zero_of_herm G hdet _ (key x)
end GlobalTheory.UnipKill
