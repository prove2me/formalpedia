-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.kernelHessian_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:52:55.199809+00:00
-- url     : https://prove2.me/submissions/0ebfc035-4c68-4f17-9330-33dff52e7544

import Definitions.hex_1a.hex_1c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ConditionalSmoothness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Definitions.hex_c9.hex_80.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelHessianStructure
import Theorems.hex_ba.hex_ec.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_kernelHessian_pairing_symmetric
import Theorems.hex_db.hex_aa.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_kernelHessian_quadratic_nonneg
import Theorems.hex_21.hex_61.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_psd_pairing_cauchy_schwarz

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r)
    {d : ℕ} (x e f : Point d) :
    O3.pairing e (kernelHessian r theta x f) ^ (2 : ℕ) ≤
      O3.pairing e (kernelHessian r theta x e) *
        O3.pairing f (kernelHessian r theta x f) := by
  exact psd_pairing_cauchy_schwarz (kernelHessian r theta x)
    (kernelHessian_pairing_symmetric hr htheta htr x)
    (kernelHessian_quadratic_nonneg hr htheta htr x) e f
end V7.Stage5AboveTwoLowerS5A2Envelope
