-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntPR.pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:30:02.422609+00:00
-- url     : https://prove2.me/submissions/8e1e6277-81c2-4aa0-88f1-3cc70226cdeb

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
import Theorems.hex_8f.hex_93.Thm_GlobalTheory_CompanionTheory_HalfIntPR_w_im_pos
import Theorems.hex_53.hex_02.Thm_GlobalTheory_CompanionTheory_HalfIntPR_one_le_Ht
import Theorems.hex_41.hex_2e.Thm_GlobalTheory_CompanionTheory_HalfIntPR_w_im_le
import Theorems.hex_b4.hex_f0.Thm_GlobalTheory_CompanionTheory_HalfIntPR_w_im_inv_le
import Theorems.hex_0b.hex_53.Thm_GlobalTheory_CompanionTheory_HalfIntPR_div_L_im
import Theorems.hex_4b.hex_94.Thm_GlobalTheory_CompanionTheory_HalfIntPR_pref_diff
import Theorems.hex_94.hex_f0.Thm_GlobalTheory_CompanionTheory_HalfIntPR_pref_meas
import Theorems.hex_c7.hex_98.Thm_GlobalTheory_CompanionTheory_HalfIntPR_pref_bound
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I
namespace GlobalTheory.CompanionTheory.HalfIntPR
theorem _root_.solution : PR := by
  intro L k ν hL
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨pref_diff L k ν hL, pref_meas L k ν, pref_bound L k ν hL, fun z => ?_⟩
  obtain ⟨-, h2, h3⟩ := one_le_Ht z
  have hY := w_im_pos z
  refine ⟨h3, h2, ?_, ?_, ?_⟩
  · rw [div_L_im]; exact div_pos hY hL0
  · rw [div_L_im]
    exact (div_le_self hY.le hLr).trans ((w_im_le z).trans h2)
  · rw [div_L_im, inv_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (w_im_inv_le z) hL0.le
end GlobalTheory.CompanionTheory.HalfIntPR
