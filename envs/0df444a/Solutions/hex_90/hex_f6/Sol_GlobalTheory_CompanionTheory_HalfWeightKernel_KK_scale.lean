-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeightKernel.KK_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:28.873955+00:00
-- url     : https://prove2.me/submissions/9b072db8-5766-4728-981c-680bc2bada67

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_67.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOneAddSq
import Theorems.hex_a6.hex_aa.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_slit_add
import Theorems.hex_db.hex_6b.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_slit_sub
import Theorems.hex_7a.hex_11.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_cpow_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightKernel
namespace GlobalTheory.CompanionTheory.HalfWeightKernel
theorem _root_.solution (α β : ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    KK α β y x = (y : ℂ) ^ (-α - β) * KK α β 1 (x / y) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  unfold KK
  have e1 : (y : ℂ) - I * x = y * (((1 : ℝ) : ℂ) - I * ((x / y : ℝ) : ℂ)) := by
    push_cast; field_simp
  have e2 : (y : ℂ) + I * x = y * (((1 : ℝ) : ℂ) + I * ((x / y : ℝ) : ℂ)) := by
    push_cast; field_simp
  rw [e1, e2, cpow_scale hy (slitPlane_ne_zero (slit_sub one_pos _)),
    cpow_scale hy (slitPlane_ne_zero (slit_add one_pos _)), sub_eq_add_neg (-α), cpow_add _ _ hy0]
  ring
end GlobalTheory.CompanionTheory.HalfWeightKernel
