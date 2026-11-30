-- Prove2me | solution 1 for GlobalTheory.ConstCompare.sizes_bounds_of_sizesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:09:07.956472+00:00
-- url     : https://prove2.me/submissions/838faea8-362e-4354-8d7d-36f47b211b59

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_18.hex_b4.Thm_GlobalTheory_ConstCompare_lrd_eq
import Theorems.hex_50.hex_ed.Thm_GlobalTheory_ConstCompare_six_le_r
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b5.hex_8c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_lrd_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
namespace GlobalTheory.ConstCompare
theorem _root_.solution (L : SizeData₂ D) (h : SizesAt L) :
    L.sc.x ^ 2 ≤ (D.R.f : ℝ) * (D.R.r : ℝ) ∧
      logdE D / (2 * (D.R.f : ℝ)) + |L.logDerivativeAtOne| ≤ 2 * L.sc.L ∧ |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps := by
  obtain ⟨hN, -, -, -, hT, hC, hQ, -⟩ := h
  have hx := L.sc.one_lt_alt
  have he := L.sc.eps_pos
  have hL : 0 < L.sc.L := Real.rpow_pos_of_pos (by linarith) _
  have hn : (1 : ℝ) ≤ D.R.n := by
    exact_mod_cast D.R.ord_pos
  have hr : (6 : ℝ) ≤ D.R.r := by exact_mod_cast six_le_r D
  have hf : (D.R.f : ℝ) = 2 * D.R.n := by unfold Ranks.f; push_cast; ring
  have hL' : |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps := hQ.2.2.2.2.2.1
  refine ⟨?_, ?_, hL'⟩
  · have h1 : L.sc.x ^ (2 : ℝ) ≤ D.R.n :=
      (Real.rpow_le_rpow_of_exponent_le hx.le (by unfold szTh; linarith)).trans hN.1
    rw [Real.rpow_two] at h1
    rw [hf]; nlinarith
  · rw [← DimensionConstantBounds.lrd_eq]
    have hq : (1 : ℝ) ≤ D.host.q := by exact_mod_cast D.host.hyp.1.pos
    have hd : (1 : ℝ) ≤ D.host.d := by exact_mod_cast D.host.hyp.2.1.pos
    have hqd : (1 : ℝ) ≤ (D.host.q : ℝ) * D.host.d := by nlinarith
    have hs : Real.sqrt ((D.host.q : ℝ) * D.host.d) ≤ (D.host.q : ℝ) * D.host.d := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h1 : D.host.rdE ≤ szCond L := by
      unfold szCond
      have := hQ.2.2.2.2.2.2.2
      nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ (D.host.QS : ℝ) / 2),
        (by positivity : (0 : ℝ) ≤ (D.host.QS : ℝ) * ((D.host.q : ℝ) * D.host.d))]
    have h0 : 1 ≤ D.host.rdE := hQ.2.2.2.2.2.2.1
    have hc1 : 1 ≤ szCond L := h0.trans h1
    have h2 : szCond L ≤ szCond L ^ 36 * (D.R.t : ℝ) ^ 150 :=
      calc szCond L = szCond L ^ 1 * 1 := by ring
        _ ≤ szCond L ^ 36 * (D.R.t : ℝ) ^ 150 :=
          mul_le_mul (pow_le_pow_right₀ hc1 (by norm_num)) (one_le_pow₀ hT.1) zero_le_one (by positivity)
    have hb : 1 ≤ L.sc.b := Real.one_le_exp hL.le
    have h3 : Real.sqrt L.sc.b ≤ L.sc.b := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h4 : D.host.rdE ≤ Real.exp L.sc.L := h1.trans (h2.trans (le_trans hC h3))
    have h5 : DimensionConstantBounds.lrd D ≤ L.sc.L := by
      unfold DimensionConstantBounds.lrd
      exact (Real.log_le_iff_le_exp (by linarith)).2 h4
    have h6 : |L.logDerivativeAtOne| ≤ L.sc.L := hL'
    linarith
end GlobalTheory.ConstCompare
