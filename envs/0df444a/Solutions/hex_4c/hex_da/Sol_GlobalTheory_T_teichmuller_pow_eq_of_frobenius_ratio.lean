-- Prove2me | solution 1 for GlobalTheory.T.teichmuller_pow_eq_of_frobenius_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:50:54.611191+00:00
-- url     : https://prove2.me/submissions/995a3d8a-e4ad-469f-b7a3-ad77d95ca6ec

import Mathlib
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerPowEqOfFrobeniusRatio
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerPowEqOfFrobeniusRatioStatement
import Theorems.hex_b8.hex_ab.Thm_GlobalTheory_PMon_Gauss_teich_eq_of_phi_ratio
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
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (w' : Formalism.Per.Acris l) (ζ : Formalism.Per.Fl l), w' ≠ 0 → φc l (tc l ζ * w') * w' = tc l ζ * w' * φc l w' → ζ ^ l = ζ := by
  first | exact @GlobalTheory.PMon.Gauss.teich_eq_of_phi_ratio | exact GlobalTheory.PMon.Gauss.teich_eq_of_phi_ratio | (intros; apply GlobalTheory.PMon.Gauss.teich_eq_of_phi_ratio <;> assumption)
