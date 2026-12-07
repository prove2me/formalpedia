-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntPR.one_le_Ht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:55.716148+00:00
-- url     : https://prove2.me/submissions/242820e7-fd96-4c02-a4e2-564a0cbf53bb

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
import Theorems.hex_7d.hex_9d.Thm_GlobalTheory_CompanionTheory_HalfIntPR_im_le_norm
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
theorem _root_.solution (z : ℍ) : z.im ≤ Ht z ∧ z.im⁻¹ ≤ Ht z ∧ 1 ≤ Ht z := by
  have hy := z.im_pos
  have hn := im_le_norm z
  have hsq : z.im ^ 2 ≤ ‖(z : ℂ)‖ ^ 2 := by gcongr
  have h1 : z.im ≤ Ht z := by
    unfold Ht
    rw [le_div_iff₀ hy]; nlinarith
  have h2 : z.im⁻¹ ≤ Ht z := by
    unfold Ht
    rw [inv_eq_one_div]
    gcongr
    nlinarith [sq_nonneg ‖(z : ℂ)‖]
  refine ⟨h1, h2, ?_⟩
  rcases le_total 1 z.im with h | h
  · exact h.trans h1
  · exact (one_le_inv₀ hy |>.2 h).trans h2
end GlobalTheory.CompanionTheory.HalfIntPR
