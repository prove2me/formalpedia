-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InvGammaStrip.g0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:19.350342+00:00
-- url     : https://prove2.me/submissions/5767796c-35cf-4272-9e5e-9e1644991ef4

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInvGammaLeReflect
import Definitions.hex_08.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisBis
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_CompanionTheory_InvGammaStrip_exists_norm_inv_Gamma_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvGammaStrip
namespace GlobalTheory.CompanionTheory.InvGammaStrip
theorem _root_.solution : G0 := by
  intro a b
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_le a b
  refine ⟨max (C * Real.exp Real.pi) Real.pi, fun z ha hb => ?_⟩
  have h1 := hC z ha hb
  set y := z.im
  have hy : |y| ≤ 1 + y ^ 2 := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (y - 1/2), sq_nonneg (y + 1/2)]
  have hpi := Real.pi_pos
  have hM1 : C * Real.exp Real.pi ≤ max (C * Real.exp Real.pi) Real.pi := le_max_left _ _
  have hM2 : Real.pi ≤ max (C * Real.exp Real.pi) Real.pi := le_max_right _ _
  calc ‖(Complex.Gamma z)⁻¹‖ ≤ C * Real.exp (Real.pi * |y|) := h1
    _ ≤ C * Real.exp (Real.pi + Real.pi * y ^ 2) := by
        gcongr; nlinarith
    _ = C * Real.exp Real.pi * Real.exp (Real.pi * y ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ max (C * Real.exp Real.pi) Real.pi * Real.exp (max (C * Real.exp Real.pi) Real.pi * y ^ 2) := by
        gcongr
end GlobalTheory.CompanionTheory.InvGammaStrip
