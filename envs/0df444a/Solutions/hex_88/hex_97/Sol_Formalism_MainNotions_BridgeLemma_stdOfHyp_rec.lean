-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.stdOfHyp_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:53:41.705075+00:00
-- url     : https://prove2.me/submissions/e5c368d9-1424-452d-b841-c4470909ad95

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Theorems.hex_ff.hex_d9.Thm_Formalism_MainNotions_BridgeLemma_std_castN
import Theorems.hex_13.hex_f3.Thm_Formalism_MainNotions_BridgeLemma_std_castM
import Theorems.hex_e2.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_std_L_ge
import Theorems.hex_be.hex_77.Thm_Formalism_MainNotions_BridgeLemma_std_b_gt
import Theorems.hex_d2.hex_5f.Thm_Formalism_MainNotions_BridgeLemma_std_isHC
import Theorems.hex_9e.hex_6b.Thm_Formalism_MainNotions_BridgeLemma_std_interlace
import Theorems.hex_a3.hex_ea.Thm_Formalism_MainNotions_BridgeLemma_std_r_add
import Theorems.hex_ff.hex_33.Thm_Formalism_MainNotions_BridgeLemma_std_sizes
import Theorems.hex_35.hex_21.Thm_Formalism_MainNotions_BridgeLemma_std_ncgap
import Theorems.hex_97.hex_b1.Thm_Formalism_MainNotions_BridgeLemma_std_kaS
import Theorems.hex_c3.hex_dd.Thm_Formalism_MainNotions_BridgeLemma_first_node_size_bounds
import Theorems.hex_b4.hex_0d.Thm_Formalism_MainNotions_BridgeLemma_std_allGaps
import Theorems.hex_a5.hex_7a.Thm_Formalism_MainNotions_BridgeLemma_std_lam_abs
import Theorems.hex_19.hex_8b.Thm_Formalism_MainNotions_BridgeLemma_std_u_abs
import Theorems.hex_68.hex_88.Thm_Formalism_MainNotions_BridgeLemma_std_shape
import Theorems.hex_a2.hex_5a.Thm_Formalism_MainNotions_BridgeLemma_std_num_nc
import Theorems.hex_7e.hex_cb.Thm_Formalism_MainNotions_BridgeLemma_std_num_bv
import Theorems.hex_fc.hex_e6.Thm_Formalism_MainNotions_BridgeLemma_numerical_bound_first_alt
import Theorems.hex_53.hex_6d.Thm_Formalism_MainNotions_BridgeLemma_numerical_bound_second_alt
import Theorems.hex_cf.hex_2b.Thm_Formalism_MainNotions_BridgeLemma_std_num_position
import Theorems.hex_85.hex_83.Thm_Formalism_MainNotions_BridgeLemma_std_position
import Theorems.hex_7e.hex_34.Thm_Formalism_MainNotions_BridgeLemma_std_cutW
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ : ℝ)
    (hCl : 8 ≤ Cl) (hCh : 0 ≤ Ch) (hβ : 2 ≤ Cβ) (hu : Cu ≤ Cβ) (hT : CT ≤ Cβ * Ch)
    (hg : 1 / 8 + 2 * Cg ≤ Cβ * Ch) (hs : 128 * |Cs| ≤ D.R.m) (hs' : |Cs'| ≤ D.R.m) :
    StdOfHyp D large₂ C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ := by
  intro H τ w w'
  obtain ⟨hm8, hmk, hk8, hDel, hf⟩ := std_sizes H hCl
  obtain ⟨hka0, hka1, hka2⟩ := std_kaS H hCl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h23, _, _⟩ := H.1
  have hb := std_b_gt D large₂
  have hb0 : 0 < large₂.sc.b := by linarith
  have hL := std_L_ge D large₂
  have hn := std_r_add D
  have hrS : 2 * (D.R.rS : ℝ) + 2 = D.R.m := by have := std_castM D; push_cast at this; exact this
  have hpw : ∀ y : ℝ, (large₂.sc.b ^ Cβ) ^ y = large₂.sc.b ^ (Cβ * y) := fun y => (Real.rpow_mul hb0.le Cβ y).symm
  have hb2 : large₂.sc.b ^ (2 : ℝ) ≤ large₂.sc.b ^ Cβ := Real.rpow_le_rpow_of_exponent_le hb.le hβ
  have hbu : large₂.sc.b ^ Cu ≤ large₂.sc.b ^ Cβ := Real.rpow_le_rpow_of_exponent_le hb.le hu
  have hT1 : ∀ w : D.what₂.Word, 1 ≤ Tr D w := fun w => by
    have := (D.mem w).A.T_prime.one_lt
    unfold Tr
    exact_mod_cast this.le
  have hT2 : ∀ w : D.what₂.Word, Tr D w ≤ (large₂.sc.b ^ Cβ) ^ (Ch * ((2 * D.R.rS + 2 : ℕ) : ℝ)) := fun w => by
    rw [hpw, std_castM]
    refine le_trans (h23 w).2 (Real.rpow_le_rpow_of_exponent_le hb.le ?_)
    have := mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ D.R.m)
    linarith
  have hn0 : (0 : ℝ) ≤ D.R.r := by positivity
  have hG1 : Cs * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 ≤
      Cl * D.R.k * (D.R.m : ℝ) ^ 4 + (D.R.r : ℝ) * (D.R.m : ℝ) ^ 10 := by
    rw [std_castM]; exact numerical_bound_first_alt _ _ _ _ _ hm8 hmk hs hCl hn0
  have hG2 : Cs' * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 ≤
      Cl * D.R.k * (D.R.m : ℝ) ^ 4 + (D.R.r : ℝ) * (D.R.m : ℝ) ^ 10 := by
    rw [std_castM]; exact numerical_bound_second_alt _ _ _ _ _ hm8 hmk hs' hCl hn0
  have hNC : Cs * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 + ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3) ≤
      Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * large₂.sc.L := by
    rw [std_castM, std_castN]
    exact std_num_nc _ _ _ _ _ _ _ hm8 (by linarith) hs hCl hf hL (by positivity) (by push_cast; linarith)
  have hbv : Cs * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 ≤ bOne D τ 1 := by
    rw [std_castN]
    exact le_trans (std_num_bv _ _ _ _ hm8 hmk hs hn0 (by linarith)) (first_node_size_bounds H hCl τ).1
  obtain ⟨hS1, hS2, hS3⟩ := std_num_position Cs _ _ _ _ hm8 hk8 hs hrS hDel
  refine ⟨⟨std_isHC H τ, std_interlace H w τ, std_interlace H w' τ, hka0, ?_, ?_, hT1 w, hT1 w', hT2 w, hT2 w',
    fun s => le_trans (std_lam_abs H hCl τ s) hb2,
    fun i => le_trans (std_u_abs H hCl w τ i) (max_le hb2 hbu),
    fun i => le_trans (std_u_abs H hCl w' τ i) (max_le hb2 hbu),
    std_allGaps H τ _ hG1, fun a b he => le_trans hNC (std_ncgap H τ a b he),
    ⟨bOne D τ 1, hbv, std_shape H hCl w τ⟩, ?_⟩, std_allGaps H τ _ hG2⟩
  · exact le_trans hka1 (Real.one_le_rpow (Real.one_le_rpow hb.le (by linarith)) hCh)
  · rw [hpw]
    exact le_trans hka2 (Real.rpow_le_rpow_of_exponent_le hb.le hg)
  · by_cases he : uS D w τ = uS D w' τ
    · exact Or.inl ⟨he, std_position H w τ _ hS1⟩
    · exact Or.inr ⟨he, std_cutW H w w' τ _ he hS2 hS3⟩
end Formalism.MainNotions.BridgeLemma
