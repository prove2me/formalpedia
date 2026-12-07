-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.clean_state_at_observation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:31:28.853585+00:00
-- url     : https://prove2.me/submissions/399c844b-aa6c-4926-89ac-695f2a73dfd6

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_e4.hex_7c.Thm_Kyprianou_Ch10_Bridges_first_strict_negative_contacts_zero

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (t : Time) (ht : 0 < t) (w : Ω) :
    letI := Classical.propDecidable
    (if (∀ s : Time, s < t → 0 ≤ X.path s w) ∧ 0 ≤ X.path t w then
      Real.toNNReal (X.path t w) else 0) =
    (if (t : Mass) < Levy.firstStrictNegative X.path w then
      Real.toNNReal (X.path t w) else 0) := by
  classical
  let τ := Levy.firstStrictNegative X.path w
  let S := {s : Mass | s ≠ ⊤ ∧ X.path s.toNNReal w < 0}
  have hInf : τ = sInf S := rfl
  by_cases ha : (t : Mass) < τ
  · have H (s : Time) (hs : s ≤ t) : 0 ≤ X.path s w := by
      by_contra! h
      have hmem : (s : Mass) ∈ S := ⟨ENNReal.coe_ne_top,by simpa using h⟩
      have hτs : τ ≤ (s : Mass) := by rw [hInf]; exact sInf_le hmem
      exact ha.not_ge (hτs.trans (ENNReal.coe_le_coe.mpr hs))
    have ha' : (t : Mass) < Levy.firstStrictNegative X.path w := ha
    have hclean : ∀ s : Time, s < t → 0 ≤ X.path s w := fun s hs => H s hs.le
    rw [if_pos (And.intro hclean (H t le_rfl)), if_pos ha']
  · rw [if_neg (show ¬ (t : Mass) < Levy.firstStrictNegative X.path w from ha)]
    split
    · rename_i hc
      have hle : (t : Mass) ≤ τ := by
        rw [hInf]
        apply le_sInf
        intro s hs
        rw [← ENNReal.coe_toNNReal hs.1,ENNReal.coe_le_coe]
        by_contra! H
        exact (hc.1 _ H).not_gt hs.2
      have he : τ = (t : Mass) := (le_of_not_gt ha).antisymm hle
      have hfin : τ ≠ ⊤ := by rw [he]; exact ENNReal.coe_ne_top
      have hpos : 0 < τ := by rw [he]; exact ENNReal.coe_pos.mpr ht
      have hz := Kyprianou.Ch10.Bridges.first_strict_negative_contacts_zero X w (hX.1 w) hfin hpos
      change X.path τ.toNNReal w = 0 at hz
      rw [he,ENNReal.toNNReal_coe] at hz
      simp [hz]
    · rfl
