-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectComplSubsetV2
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:36.129254+00:00
-- url     : https://prove2.me/submissions/3e6c3a15-58d1-4175-a690-3d81bc0ba5d0

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Tactic.NormNum
set_option autoImplicit false
open Filter
open scoped NNReal ENNReal

open Kyprianou.Ch06

private def witnessData : ExcursionMarkDataV2 := ((fun _ => -1), ⊤, 1, none)

private theorem witnessValid : ValidExcursionMarkV2 witnessData := by
  change (0 : WithTop NNReal) < ⊤ ∧
    (∀ r : NNReal, 0 < r → (r : WithTop NNReal) < ⊤ → (-1 : ℝ) < 0) ∧
    (∀ r : NNReal, ContinuousWithinAt (fun _ : NNReal => (-1 : ℝ)) (Set.Ici r) r) ∧
    (∀ r : NNReal, 0 < r → ∃ y : ℝ,
      Tendsto (fun _ : NNReal => (-1 : ℝ)) (nhdsWithin r (Set.Iio r)) (nhds y)) ∧
    (1 : ENNReal) = (⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < ⊤},
      ENNReal.ofReal (-(-1 : ℝ))) ∧
    (if (⊤ : WithTop NNReal) = ⊤ then (none : Option NNReal) = none else _)
  refine ⟨WithTop.coe_lt_top (0 : NNReal), ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr ht
    norm_num
  · intro r
    exact continuousWithinAt_const
  · intro r hr
    exact ⟨-1, tendsto_const_nhds⟩
  · apply le_antisymm
    · have hpoint : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < ⊤} :=
        ⟨1, by simp⟩
      exact le_iSup_of_le hpoint (by norm_num)
    · apply iSup_le
      intro r
      norm_num
  · simp only [ite_true]


theorem solution : ¬ (∀ (L1 : Set NNReal) (m1 : Set ExcursionMarkV2)
    (L2 : Set NNReal) (m2 : Set ExcursionMarkV2),
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1}ᶜ ⊆
      {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m1 ∪ m2} ∪
      {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1ᶜ ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)})) := by
  intro h
  let z : ExcursionMarkV2 := ⟨witnessData, witnessValid⟩
  have hh := h Set.univ ∅ ∅ ∅
  have hmem : (0, z) ∈ ({a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ (∅ : Set ExcursionMarkV2)}ᶜ) := by simp
  have hf := hh hmem
  simpa using hf
