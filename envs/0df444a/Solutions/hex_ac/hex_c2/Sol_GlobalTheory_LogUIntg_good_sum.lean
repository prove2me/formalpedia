-- Prove2me | solution 1 for GlobalTheory.LogUIntg.good_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:44.531096+00:00
-- url     : https://prove2.me/submissions/633c47a8-5714-4978-898c-0ab077e00c70

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU MvPolynomial Finset
open GlobalTheory GlobalTheory.LogUIntg
namespace GlobalTheory.LogUIntg
theorem _root_.solution {n : ℕ} {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ)
    (hf : ∀ x ∈ t, Good n (f x)) : Good n (∑ x ∈ t, f x) := by
  intro i j h
  rw [coeff_sum, Finset.mul_sum]
  exact Finset.dvd_sum fun x hx => hf x hx i j h
end GlobalTheory.LogUIntg
