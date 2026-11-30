-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_kaS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:49:25.462695+00:00
-- url     : https://prove2.me/submissions/13bea19e-4bbd-4189-93dc-95984e7e5a8a

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Theorems.hex_e2.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_std_L_ge
import Theorems.hex_be.hex_77.Thm_Formalism_MainNotions_BridgeLemma_std_b_gt
import Theorems.hex_ab.hex_be.Thm_Formalism_MainNotions_BridgeLemma_std_log_b
import Theorems.hex_ff.hex_33.Thm_Formalism_MainNotions_BridgeLemma_std_sizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (H : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hCl : 8 ≤ Cl) :
    0 < kaS D ∧ kaS D ≤ 1 ∧ (kaS D)⁻¹ ≤ large₂.sc.b ^ (1 / 8 + 2 * Cg) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, h12, h13, h14, h15, _, _, _, h19, _⟩ := H.1
  obtain ⟨hm8, hmk, _, _, _⟩ := std_sizes H hCl
  have hb := std_b_gt D large₂
  have hb0 : 0 < large₂.sc.b := by linarith
  have hL := std_L_ge D large₂
  have hkb : (8 : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := by nlinarith
  have hkb8 : (8 : ℝ) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := by
    calc (8 : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := hkb
      _ = ((D.R.k : ℝ) * large₂.sc.b) ^ 1 := (pow_one _).symm
      _ ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hg0 : (8 : ℝ) ≤ (D.host.g 0 : ℝ) := le_trans hkb8 h12
  have hg1 : (8 : ℝ) ≤ (D.host.g 1 : ℝ) := le_trans hkb8 h14
  have hv : D.host.v = D.host.rdE / 2 := rfl
  have hrd : 2 ≤ D.host.rdE := by rw [hv] at h19; linarith
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hka : kaS D = Real.pi / (D.host.rdE / 2) / ((D.host.g 0 : ℝ) * D.host.g 1) := rfl
  have hgg : (64 : ℝ) ≤ (D.host.g 0 : ℝ) * D.host.g 1 := by nlinarith
  have hrdb : D.host.rdE ≤ large₂.sc.b ^ ((1 : ℝ) / 8) := by
    rw [Real.le_rpow_iff_log_le (by linarith) hb0, std_log_b]
    refine le_trans h11 ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨by rw [hka]; positivity, ?_, ?_⟩
  · rw [hka, div_div, div_le_one (by positivity)]
    have h1 : (1 : ℝ) * 64 ≤ D.host.rdE / 2 * ((D.host.g 0 : ℝ) * D.host.g 1) :=
      mul_le_mul (by linarith) hgg (by norm_num) (by linarith)
    linarith
  · have hinv : (kaS D)⁻¹ = D.host.rdE * ((D.host.g 0 : ℝ) * D.host.g 1) / (2 * Real.pi) := by
      rw [hka]
      have : D.host.rdE ≠ 0 := by linarith
      have : (D.host.g 0 : ℝ) ≠ 0 := by linarith
      have : (D.host.g 1 : ℝ) ≠ 0 := by linarith
      field_simp
    rw [hinv]
    have e : large₂.sc.b ^ (1 / 8 + 2 * Cg) = large₂.sc.b ^ ((1 : ℝ) / 8) * (large₂.sc.b ^ Cg * large₂.sc.b ^ Cg) := by
      rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]; congr 1; ring
    rw [e]
    have h1 : (D.host.g 0 : ℝ) * D.host.g 1 ≤ large₂.sc.b ^ Cg * large₂.sc.b ^ Cg :=
      mul_le_mul h13 h15 (by linarith) (by positivity)
    have h2 : D.host.rdE * ((D.host.g 0 : ℝ) * D.host.g 1) ≤
        large₂.sc.b ^ ((1 : ℝ) / 8) * (large₂.sc.b ^ Cg * large₂.sc.b ^ Cg) :=
      mul_le_mul hrdb h1 (by positivity) (by positivity)
    exact le_trans (div_le_self (by positivity) (by linarith)) h2
end Formalism.MainNotions.BridgeLemma
