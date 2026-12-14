-- Prove2me | solution 1 for GlobalTheory.EisModular.moeb_mem
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:43:18.918337+00:00
-- url     : https://prove2.me/submissions/1def41ff-1d11-4c3b-a1b6-f0503f5c61e1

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

theorem solution {a b c d : F} (h : a * d - b * c = 1) {z : Emb F → ℂ} (hz : z ∈ halfSpace F) :
    moeb a b c d z ∈ halfSpace F := by
  intro τ
  have hy : 0 < (z τ).im := hz τ
  have hdet : τ a * τ d - τ b * τ c = 1 := by
    have h' := congrArg τ h
    rw [map_sub, map_mul, map_mul, map_one] at h'
    exact h'
  show 0 < (GlobalTheory.EisModular.moeb a b c d z τ).im
  simp only [GlobalTheory.EisModular.moeb]
  have hden : ((τ c : ℂ) * z τ + (τ d : ℂ)) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.zero_im, Complex.zero_re] at him hre
    have hc : τ c = 0 := by
      have h1 : τ c * (z τ).im = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · linarith
    have hd : τ d = 0 := by
      rw [hc] at hre
      linarith
    rw [hc, hd] at hdet
    linarith
  have hpos : 0 < Complex.normSq ((τ c : ℂ) * z τ + (τ d : ℂ)) := Complex.normSq_pos.2 hden
  rw [Complex.div_im]
  have key : ((τ a : ℂ) * z τ + (τ b : ℂ)).im * ((τ c : ℂ) * z τ + (τ d : ℂ)).re
      - ((τ a : ℂ) * z τ + (τ b : ℂ)).re * ((τ c : ℂ) * z τ + (τ d : ℂ)).im = (z τ).im := by
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
      Complex.ofReal_re]
    linear_combination (z τ).im * hdet
  rw [← sub_div, key]
  exact div_pos hy hpos
