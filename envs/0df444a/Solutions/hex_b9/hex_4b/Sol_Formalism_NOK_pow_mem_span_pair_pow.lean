-- Prove2me | solution 1 for Formalism.NOK.pow_mem_span_pair_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:30:43.413616+00:00
-- url     : https://prove2.me/submissions/86f920ed-0114-43b7-9825-97f81a036a68

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6b.hex_8e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaHLift
import Definitions.hex_5a.hex_d5.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactVariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution {R : Type} [CommRing R] (a b p : R) (z c m : ℕ)
    (hp : p ∈ Ideal.span {a, b}) (h : c + m ≤ z + 1) :
    p ^ z ∈ Ideal.span {a ^ c, b ^ m} := by
  obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.mp hp
  rw [add_pow]
  refine Ideal.sum_mem _ (fun i hi => ?_)
  have hiz : i ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hci : c ≤ i
  · have e : (s * a) ^ i * (t * b) ^ (z - i) * (z.choose i : R)
        = (s ^ i * a ^ (i - c) * (t * b) ^ (z - i) * (z.choose i : R)) * a ^ c := by
      rw [mul_pow]
      conv_lhs => rw [show a ^ i = a ^ (i - c) * a ^ c by rw [← pow_add, Nat.sub_add_cancel hci]]
      ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · have hm : m ≤ z - i := by omega
    have e : (s * a) ^ i * (t * b) ^ (z - i) * (z.choose i : R)
        = ((s * a) ^ i * t ^ (z - i) * b ^ (z - i - m) * (z.choose i : R)) * b ^ m := by
      rw [mul_pow t b]
      conv_lhs => rw [show b ^ (z - i) = b ^ (z - i - m) * b ^ m by
        rw [← pow_add, Nat.sub_add_cancel hm]]
      ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
end Formalism.NOK
