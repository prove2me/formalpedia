-- Prove2me | solution 1 for GlobalTheory.LogUIntg.good_C_mul_pow_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:36:42.418785+00:00
-- url     : https://prove2.me/submissions/0043a3fe-2338-4d26-a1f8-e7762251c910

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd
import Theorems.hex_ac.hex_c2.Thm_GlobalTheory_LogUIntg_good_sum
import Theorems.hex_c5.hex_30.Thm_GlobalTheory_LogUIntg_good_atom
import Theorems.hex_3b.hex_16.Thm_GlobalTheory_LogUIntg_C_mul_pow_u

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
theorem _root_.solution (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n) :
    Good n (C ((n.factorial / K : ℕ) : ℤ) * (X 0 + X 1 + X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ^ K) := by
  rw [C_mul_pow_u]
  refine good_sum _ _ fun s hs => good_sum _ _ fun a ha => ?_
  rw [Finset.mem_range] at hs ha
  exact good_atom n K s a hK1 hKn (by omega) (by omega)
end GlobalTheory.LogUIntg
