-- Prove2me | solution 1 for GlobalTheory.EisModular.eisTerm_moeb
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:33:24.623612+00:00
-- url     : https://prove2.me/submissions/8b969d03-7af9-4280-8b4a-595973dabe76

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualIffLatM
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

theorem solution {a b c d : F} (h : a * d - b * c = 1) {z : Emb F → ℂ} (hz : z ∈ halfSpace F) (k : ℕ)
    (σ : ℂ) (p : F × F) :
    eisTerm k σ (moeb a b c d z) p =
      (∏ τ, den c d z τ) ^ k * ((‖∏ τ, den c d z τ‖ : ℝ) : ℂ) ^ (2 * σ) * eisTerm k σ z (pairAct a b c d p) := by
  have hden : ∀ τ : Emb F, den c d z τ ≠ 0 := by
    intro τ h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp only [GlobalTheory.EisModular.den, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero, Complex.add_re, Complex.mul_re,
      Complex.zero_re, sub_zero] at him hre
    have hzτ : 0 < (z τ).im := hz τ
    have hc : τ c = 0 := by
      rcases mul_eq_zero.mp him with h1 | h1
      · exact h1
      · exact absurd h1 hzτ.ne'
    rw [hc, zero_mul, zero_add] at hre
    have hc' : c = 0 := (map_eq_zero_iff τ τ.injective).mp hc
    have hd' : d = 0 := (map_eq_zero_iff τ τ.injective).mp hre
    rw [hc', hd', mul_zero, mul_zero, sub_zero] at h
    exact zero_ne_one h
  have hlat : ∀ τ : Emb F, GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.latPt (moeb a b c d z) p τ =
      GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.latPt z (pairAct a b c d p) τ / den c d z τ := by
    intro τ
    have h0 := hden τ
    simp only [GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.latPt,
      GlobalTheory.EisModular.moeb, GlobalTheory.EisModular.pairAct,
      GlobalTheory.EisModular.den] at h0 ⊢
    simp only [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]
    rw [eq_div_iff h0]
    have hN := div_mul_cancel₀ ((τ a : ℂ) * z τ + (τ b : ℂ)) h0
    linear_combination (2 * (Real.pi : ℂ) * Complex.I * (τ p.2 : ℂ)) * hN
  have hprod : ∏ τ, GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.latPt (moeb a b c d z) p τ =
      (∏ τ, GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.latPt z (pairAct a b c d p) τ) /
        ∏ τ, den c d z τ := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun τ _ => hlat τ)
  simp only [GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.eisTerm]
  rw [hprod, norm_div, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), neg_mul]
  simp only [Complex.cpow_neg, inv_div, div_inv_eq_mul]
  ring
