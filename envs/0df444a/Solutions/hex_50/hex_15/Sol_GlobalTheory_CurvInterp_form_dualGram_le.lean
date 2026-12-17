-- Prove2me | solution 1 for GlobalTheory.CurvInterp.form_dualGram_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:48.655484+00:00
-- url     : https://prove2.me/submissions/5512d53f-dec8-4479-be9c-3e6ec47f9adc

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_4e.hex_88.Thm_GlobalTheory_CurvInterp_form_dualGram_star
import Theorems.hex_bd.hex_aa.Thm_GlobalTheory_CurvInterp_star_mulVec_dualGram
import Theorems.hex_43.hex_f4.Thm_GlobalTheory_CurvInterp_gnorm_dualGram_star
import Theorems.hex_ec.hex_27.Thm_GlobalTheory_CurvInterp_posDef_dualGram
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_c8.hex_e0.Thm_GlobalTheory_HermFrame_gnorm_sq
import Theorems.hex_1e.hex_4f.Thm_GlobalTheory_HermFrame_norm_form_le
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CurvInterp
theorem _root_.solution {M M' : Matrix n n ℂ} (hM : M.PosDef) (hM' : M'.PosDef) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ y, (form M' y y).re ≤ c * (form M y y).re) (u : n → ℂ) :
    (form (dualGram M) u u).re ≤ c * (form (dualGram M') u u).re := by
  have hu : IsUnit M.det := (isUnit_iff_isUnit_det _).1 hM.isUnit
  have hu' : IsUnit M'.det := (isUnit_iff_isUnit_det _).1 hM'.isUnit
  have hK := posDef_dualGram hM
  have hK' := posDef_dualGram hM'
  have hy : star (Mᵀ *ᵥ (dualGram M *ᵥ star u)) = u := star_mulVec_dualGram hu u
  set y := dualGram M *ᵥ star u
  have h1 : gnorm (dualGram M) u ^ 2 ≤ gnorm (dualGram M') u * gnorm M' y := by
    calc gnorm (dualGram M) u ^ 2 = (form (dualGram M) u u).re := gnorm_sq hK.posSemidef u
      _ = (form (dualGram M) u (star (Mᵀ *ᵥ y))).re := by rw [hy]
      _ = (form (dualGram M') u (star (M'ᵀ *ᵥ y))).re := by
          rw [form_dualGram_star hu, form_dualGram_star hu']
      _ ≤ ‖form (dualGram M') u (star (M'ᵀ *ᵥ y))‖ := Complex.re_le_norm _
      _ ≤ gnorm (dualGram M') u * gnorm (dualGram M') (star (M'ᵀ *ᵥ y)) :=
          norm_form_le hK'.posSemidef _ _
      _ = _ := by rw [gnorm_dualGram_star hM'.isHermitian hu']
  have h2 : gnorm M' y ^ 2 ≤ c * gnorm (dualGram M) u ^ 2 := by
    rw [← hy, gnorm_dualGram_star hM.isHermitian hu, gnorm_sq hM.posSemidef,
      gnorm_sq hM'.posSemidef]
    exact h y
  rw [← gnorm_sq hK.posSemidef, ← gnorm_sq hK'.posSemidef]
  set N := gnorm (dualGram M) u
  set N' := gnorm (dualGram M') u
  set P := gnorm M' y
  have hN : 0 ≤ N := gnorm_nonneg _ _
  have hN' : 0 ≤ N' := gnorm_nonneg _ _
  have hP : 0 ≤ P := gnorm_nonneg _ _
  have h3 : N ^ 2 * N ^ 2 ≤ (c * N' ^ 2) * N ^ 2 := by
    calc N ^ 2 * N ^ 2 ≤ (N' * P) * (N' * P) :=
          mul_le_mul h1 h1 (sq_nonneg _) (mul_nonneg hN' hP)
      _ = N' ^ 2 * P ^ 2 := by ring
      _ ≤ N' ^ 2 * (c * N ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  rcases (sq_nonneg N).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hc (sq_nonneg _)
  · exact le_of_mul_le_mul_right h3 h0
end GlobalTheory.CurvInterp
