-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CFin.Ratio.ext_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:49.955987+00:00
-- url     : https://prove2.me/submissions/97f66ad5-8f8b-4f30-bda3-4f9ac7881324

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound
import Theorems.hex_57.hex_52.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_of_ge
import Theorems.hex_3f.hex_b9.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_pos
import Theorems.hex_90.hex_c7.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_step
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
theorem _root_.solution (hc : 0 < c) (ht : t ∈ cone r c) (n : ℕ) : (min c 1) ^ r ≤ ext t n := by
  have hc' : 0 < min c 1 := lt_min hc one_pos
  have hc1 : min c 1 ≤ 1 := min_le_right _ _
  have key : ∀ k n, n + k = r → (min c 1) ^ k ≤ ext t n := by
    intro k
    induction k with
    | zero => intro n hn; rw [pow_zero, ext_of_ge t (by omega)]
    | succ k ih =>
      intro n hn
      have h1 := ih (n + 1) (by omega)
      have h2 := ext_step ht (j := n) (by omega)
      have h3 : min c 1 * ext t (n + 1) ≤ c * ext t (n + 1) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (ext_pos ht _).le
      calc (min c 1) ^ (k + 1) = min c 1 * (min c 1) ^ k := by ring
        _ ≤ min c 1 * ext t (n + 1) := mul_le_mul_of_nonneg_left h1 hc'.le
        _ ≤ _ := h3.trans h2
  by_cases hn : n ≤ r
  · calc (min c 1) ^ r ≤ (min c 1) ^ (r - n) := pow_le_pow_of_le_one hc'.le hc1 (by omega)
      _ ≤ _ := key (r - n) n (by omega)
  · rw [ext_of_ge t (by omega)]; exact pow_le_one₀ hc'.le hc1
end GlobalTheory.CompanionTheory.CFin.Ratio
