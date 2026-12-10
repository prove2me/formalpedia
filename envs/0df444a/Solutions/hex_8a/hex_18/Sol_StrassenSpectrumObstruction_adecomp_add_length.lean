-- Prove2me | solution 1 for StrassenSpectrumObstruction.adecomp_add_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:42:49.784376+00:00
-- url     : https://prove2.me/submissions/044f1b2d-d6cb-43c8-ab69-0ef05a017bb4

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_75.hex_bb.Thm_StrassenSpectrumObstruction_listSum_append

open StrassenSpectrumObstruction

theorem solution {S : Type} (R : StrassenSemiring S) (A : S → Prop)
    (hzero_le : ∀ x, R.le R.zero x)
    {s t : S} (ds : ADecomp R A s) (dt : ADecomp R A t) :
    ∃ dst : ADecomp R A (R.add s t), dst.elems.length = ds.elems.length + dt.elems.length := by
  have hs_le : R.le s (R.add s t) := by
    have h1 := R.add_le_add s s R.zero t (R.le_refl s) (hzero_le t)
    rw [R.add_comm s R.zero, R.zero_add] at h1
    exact h1
  have ht_le : R.le t (R.add s t) := by
    have h1 := R.add_le_add R.zero s t t (hzero_le s) (R.le_refl t)
    rw [R.zero_add] at h1
    exact h1
  refine ⟨{
    elems := ds.elems ++ dt.elems
    mem_A := fun z hz => by
      rw [List.mem_append] at hz
      rcases hz with h1 | h2
      · exact ds.mem_A z h1
      · exact dt.mem_A z h2
    each_le := fun z hz => by
      rw [List.mem_append] at hz
      rcases hz with h1 | h2
      · exact R.le_trans z s _ (ds.each_le z h1) hs_le
      · exact R.le_trans z t _ (dt.each_le z h2) ht_le
    sum_ge := by
      rw [listSum_append]
      exact R.add_le_add _ _ _ _ ds.sum_ge dt.sum_ge
  }, List.length_append⟩
