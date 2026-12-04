-- Prove2me | solution 1 for intrinsicJumpCountStrictFutureShiftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:00:42.055177+00:00
-- url     : https://prove2.me/submissions/ebf5fd41-2760-417a-9be4-dddede0dc754

import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Kyprianou.Ch04
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω) (s u : NNReal)
    (hx : Measurable (fun t => X t w)) (hl : Measurable (fun t => L t w))
    (B : Set ℝ) (hB : MeasurableSet B) :
    pathJumpMeasure X L w (Ioc (s : ℝ) ((s + u : NNReal) : ℝ) ×ˢ B) =
      pathJumpMeasure (fun t v => X (s + t) v - X s v) (fun t v => L (s + t) v - X s v) w
        (Ioc (0 : ℝ) (u : ℝ) ×ˢ B) := by
  let C (t : NNReal) := X t w - L t w
  have hShift : Measurable (fun t : NNReal => s + t) := measurable_const.add measurable_id
  rw [pathJumpMeasureCountV1 X L w hx hl _ (measurableSet_Ioc.prod hB),
    pathJumpMeasureCountV1 _ _ w ((hx.comp hShift).sub_const _) ((hl.comp hShift).sub_const _)
      _ (measurableSet_Ioc.prod hB)]
  let A : Set NNReal := {t | 0 < t ∧ X t w ≠ L t w ∧ ((t : ℝ), C t) ∈ Ioc (s : ℝ) ((s+u : NNReal) : ℝ) ×ˢ B}
  let D : Set NNReal := {t | 0 < t ∧ X (s+t) w ≠ L (s+t) w ∧ t ≤ u ∧ C (s+t) ∈ B}
  have he : ({t : NNReal | 0 < t ∧
      X (s+t) w - X s w ≠ L (s+t) w - X s w ∧
      ((t : ℝ), X (s+t) w - X s w - (L (s+t) w - X s w)) ∈ Ioc (0 : ℝ) (u : ℝ) ×ˢ B}) = D := by
    ext t
    simp only [D, C, mem_ofPred_eq, mem_prod, mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
    rw [show X (s+t) w - X s w - (L (s+t) w - X s w) = X (s+t) w - L (s+t) w by ring]
    have hne : (X (s + t) w - X s w ≠ L (s + t) w - X s w) ↔
        X (s + t) w ≠ L (s + t) w := by
      constructor <;> intro h he <;> apply h
      · rw [he]
      · linarith
    rw [hne]
    tauto
  rw [he]
  have hab (t : NNReal) : t ∈ D → s + t ∈ A := by
    intro ht
    refine ⟨(zero_le : 0 ≤ s).trans_lt (lt_add_of_pos_right s ht.1), ht.2.1, ?_⟩
    exact ⟨⟨by exact_mod_cast lt_add_of_pos_right s ht.1,
      by exact_mod_cast (show s+t ≤ s+u from add_le_add_right ht.2.2.1 s)⟩, ht.2.2.2⟩
  have hba (t : NNReal) (ht : t ∈ A) : t - s ∈ D := by
    have hst : s < t := by exact_mod_cast ht.2.2.1.1
    have htu : t ≤ s+u := by exact_mod_cast ht.2.2.1.2
    have hrec : s + (t - s) = t := add_tsub_cancel_of_le hst.le
    refine ⟨tsub_pos_of_lt hst, ?_, (tsub_le_iff_right).2 (by simpa [add_comm] using htu), ?_⟩
    · rw [hrec]; exact ht.2.1
    · rw [hrec]; exact ht.2.2.2
  let e : D ≃ A :=
    { toFun := fun t => ⟨s+t,hab t t.property⟩
      invFun := fun t => ⟨t-s,hba t t.property⟩
      left_inv := fun t => Subtype.ext (add_tsub_cancel_left s t)
      right_inv := fun t => Subtype.ext (add_tsub_cancel_of_le (by exact_mod_cast t.property.2.2.1.1.le)) }
  change (A.encard : ENNReal) = (D.encard : ENNReal)
  exact congrArg ENat.toENNReal (ENat.card_congr e.symm)

