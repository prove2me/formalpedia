-- Prove2me | solution 1 for GlobalTheory.T.acrisValuation_sub_eq_int_mul_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:08:14.631338+00:00
-- url     : https://prove2.me/submissions/6aede19e-8b0b-48a3-b23b-28a7683bd9b1

import Mathlib
import Definitions.hex_96.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationSubEqIntMulRadius
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_6e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationSubEqIntMulRadiusStatement
import Theorems.hex_e6.hex_94.Thm_GlobalTheory_PMon_Gauss_vr_sub_eq_int_mul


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (h s : ℕ), s < h → ∀ w w' : Formalism.Per.Acris l, (φc l)^[h] w' = (l : Formalism.Per.Acris l) ^ s * w' → w ≠ 0 → w' ≠ 0 → φc l w * w' = w * φc l w' → ∃ n : ℤ, ∀ r ∈ Set.Ioc (0 : ℝ) 1, vr l r w - vr l r w' = n * r := by
  first | exact @GlobalTheory.PMon.Gauss.vr_sub_eq_int_mul | exact GlobalTheory.PMon.Gauss.vr_sub_eq_int_mul | (intros; apply GlobalTheory.PMon.Gauss.vr_sub_eq_int_mul <;> assumption)
end _root_.GlobalTheory.T
