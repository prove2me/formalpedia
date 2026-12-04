-- Prove2me | solution 1 for GlobalTheory.PHomCalc.const_of_rightAffine_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:12.724817+00:00
-- url     : https://prove2.me/submissions/423e2db9-4db8-48a7-b8e5-935e06c0621e

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinear
import Theorems.hex_67.hex_e6.Thm_GlobalTheory_PHomCalc_RightAffine_hasDerivWithinAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PHomCalc
namespace GlobalTheory.PHomCalc
theorem _root_.solution {H : ℝ → ℝ} (hc : ContinuousOn H (Set.Ioc 0 1))
    (hd : ∀ r ∈ Set.Ioo (0:ℝ) 1, RightAffine H r 0) : ∀ x ∈ Set.Ioc (0:ℝ) 1, H x = H 1 := by
  intro x hx
  have := constant_of_has_deriv_right_zero
    (hc.mono (fun y hy => ⟨by linarith [hx.1, hy.1], hy.2⟩))
    (fun y hy => (hd y ⟨by linarith [hx.1, hy.1], hy.2⟩).hasDerivWithinAt) 1 ⟨hx.2, le_rfl⟩
  exact this.symm
end GlobalTheory.PHomCalc
