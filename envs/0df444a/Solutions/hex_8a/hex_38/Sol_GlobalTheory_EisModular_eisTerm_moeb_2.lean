-- Prove2me | solution 2 for GlobalTheory.EisModular.eisTerm_moeb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T10:20:56.967627+00:00
-- url     : https://prove2.me/submissions/381a8356-e4fa-4f42-88ec-8d6e9bf9eeab

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualIffLatM
import Theorems.hex_ea.hex_e6.Thm_GlobalTheory_EisModular_latPt_moeb
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
open NumberField Complex GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.RealMult GlobalTheory.LatJet
open GlobalTheory GlobalTheory.EisModular
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.EisModular
theorem _root_.solution {a b c d : F} (h : a * d - b * c = 1) {z : Emb F → ℂ} (hz : z ∈ halfSpace F) (k : ℕ)
    (σ : ℂ) (p : F × F) :
    eisTerm k σ (moeb a b c d z) p =
      (∏ τ, den c d z τ) ^ k * ((‖∏ τ, den c d z τ‖ : ℝ) : ℂ) ^ (2 * σ) * eisTerm k σ z (pairAct a b c d p) := by
  have hprod : ∏ τ, latPt (moeb a b c d z) p τ = (∏ τ, latPt z (pairAct a b c d p) τ) / ∏ τ, den c d z τ := by
    simp_rw [latPt_moeb h hz p]
    rw [Finset.prod_div_distrib]
  unfold eisTerm
  rw [hprod]
  generalize ∏ τ, latPt z (pairAct a b c d p) τ = P
  generalize ∏ τ, den c d z τ = Q
  have harg : ((‖Q‖ : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]; exact Real.pi_pos.ne
  have hQ : (((‖Q‖⁻¹ : ℝ)) : ℂ) ^ (-2 * σ) = ((‖Q‖ : ℝ) : ℂ) ^ (2 * σ) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg, neg_mul, neg_neg]
  have hN : ((‖P / Q‖ : ℝ) : ℂ) ^ (-2 * σ) = ((‖P‖ : ℝ) : ℂ) ^ (-2 * σ) * ((‖Q‖ : ℝ) : ℂ) ^ (2 * σ) := by
    rw [norm_div, div_eq_mul_inv, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _)), hQ]
  rw [hN, inv_div, div_eq_mul_inv, mul_pow]
  ring
end GlobalTheory.EisModular
