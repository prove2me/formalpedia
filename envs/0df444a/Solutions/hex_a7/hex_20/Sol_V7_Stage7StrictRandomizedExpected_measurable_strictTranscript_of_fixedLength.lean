-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.measurable_strictTranscript_of_fixedLength
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:38.045249+00:00
-- url     : https://prove2.me/submissions/b1462f14-71dc-4f78-86f4-1a476c3c1e31

import Definitions.hex_3c.hex_be.Def_V7_Proofs_Stage6StrictDeterministic_Closure
import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω] {trace : Ω → StrictTranscript} {n : ℕ}
    (hlen : ∀ ω, (trace ω).length = n)
    (hcoord : ∀ (k : ℕ) (hk : k < n),
      Measurable (fun ω => (trace ω)[k]'(by simpa [hlen ω] using hk))) :
    Measurable trace := by
  change @Measurable Ω StrictTranscript _
    (MeasurableSpace.generateFrom {s : Set StrictTranscript |
      (∃ m : ℕ, s = {tr | tr.length = m}) ∨
      ∃ (k : ℕ) (B : Set StrictObservation), MeasurableSet B ∧
        s = {tr | ∃ obs ∈ B, (tr.drop k).head? = some obs}}) trace
  apply measurable_generateFrom
  intro s hs
  rcases hs with ⟨m, rfl⟩ | ⟨k, B, hB, rfl⟩
  · by_cases hnm : n = m
    · simpa [Set.preimage_setOf_eq, hlen, hnm] using
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set Ω))
    · simpa [Set.preimage_setOf_eq, hlen, hnm] using
        (MeasurableSet.empty : MeasurableSet (∅ : Set Ω))
  · by_cases hk : k < n
    · have hm := (hcoord k hk) hB
      convert hm using 1
      ext ω
      rw [Set.mem_preimage, Set.mem_setOf_eq, List.head?_drop,
        List.getElem?_eq_getElem (by simpa [hlen ω] using hk)]
      simp
    · have hnone : ∀ ω, (trace ω)[k]? = none := by
        intro ω
        rw [List.getElem?_eq_none]
        simpa [hlen ω] using hk
      have hempty : trace ⁻¹' {tr | ∃ obs ∈ B, (tr.drop k).head? = some obs} = ∅ := by
        ext ω
        rw [Set.mem_preimage, Set.mem_setOf_eq, List.head?_drop, hnone ω]
        simp
      rw [hempty]
      exact MeasurableSet.empty
end V7.Stage7StrictRandomizedExpected
