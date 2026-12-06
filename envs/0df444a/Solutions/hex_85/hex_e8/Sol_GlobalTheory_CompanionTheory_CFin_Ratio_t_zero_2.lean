-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CFin.Ratio.t_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:26:51.988483+00:00
-- url     : https://prove2.me/submissions/e158cd1d-eb24-4e34-bb2c-dda1c96c249d

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound
import Theorems.hex_f5.hex_ba.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_of_lt
import Theorems.hex_57.hex_52.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_of_ge
import Theorems.hex_04.hex_da.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_bnd
import Theorems.hex_4c.hex_e2.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_no_deep_of_cnt_card
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Ratio
variable {r : ℕ} {c t₁ : ℝ} {t : Fin r → ℝ}
namespace GlobalTheory.CompanionTheory.CFin.Ratio
theorem _root_.solution (hc : 0 < c) (ht1 : 1 ≤ t₁) (ht : t ∈ cone r c) {i : Fin r}
    (h : cnt (deep t₁ t) i = (deep t₁ t).card) :
    t i ≤ bnd r c t₁ ∧ 1 ≤ bnd r c t₁ * t i := by
  have := ext_bnd hc ht1 ht (i := i.val) (l := r) i.isLt.le le_rfl
    (fun j hj a _ => no_deep_of_cnt_card h ⟨j, hj⟩ (show i ≤ (⟨j, hj⟩ : Fin r) from a))
  rw [ext_of_lt t i.isLt, ext_of_ge t le_rfl, mul_one] at this
  exact this
end GlobalTheory.CompanionTheory.CFin.Ratio
