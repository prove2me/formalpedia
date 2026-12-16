-- Prove2me | solution 1 for TailRiskSharing.VaRConv.nfold_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:40:03.545226+00:00
-- url     : https://prove2.me/submissions/396adeb2-2ec7-4e3f-a816-87419659ab77

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.EReal.Operations
import Definitions.hex_4f.hex_9e.Def_TailRiskSharing_VaRConv_Setting

open MeasureTheory TailRiskSharing.VaRConv

private theorem splitLast {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (R : Fin (n+1) → (Ω → ℝ) → ℝ) (X : Ω → ℝ) (hX : Measurable X) :
    infConv L0 R X = infConv2E L0 (infConv L0 (fun i : Fin n => R i.castSucc)) (R (Fin.last n)) X := by
  unfold infConv2E infConv
  apply le_antisymm
  · -- Append the last position to any allocation of the first summand.
    refine le_iInf fun yz => le_iInf fun hyz => ?_
    apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp
    refine le_iInf fun ys => le_iInf fun hys => EReal.sub_le_of_le_add ?_
    let xs : Fin (n+1) → Ω → ℝ := Fin.snoc (α := fun _ => Ω → ℝ) ys yz.2
    have hxs : xs ∈ Allocations L0 (n+1) X := by
      constructor
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [xs, Fin.snoc_last] using hyz.2.1
        · simpa only [xs, Fin.snoc_castSucc] using hys.1 j
      · intro w
        rw [Fin.sum_univ_castSucc]
        simp only [xs, Fin.snoc_castSucc, Fin.snoc_last, hys.2 w]
        exact hyz.2.2 w
    refine iInf_le_of_le xs (iInf_le_of_le hxs ?_)
    rw [Fin.sum_univ_castSucc, EReal.coe_add]
    simp only [xs, Fin.snoc_castSucc, Fin.snoc_last, le_refl]
  · -- Conversely split a given full allocation into a prefix and a last component.
    refine le_iInf fun xs => le_iInf fun hxs => ?_
    let z := xs (Fin.last n)
    let y : Ω → ℝ := fun w => X w - z w
    let ys : Fin n → Ω → ℝ := fun i => xs i.castSucc
    have hz : Measurable z := hxs.1 (Fin.last n)
    have hy : Measurable y := hX.sub hz
    have hys : ys ∈ Allocations L0 n y := by
      refine ⟨fun i => hxs.1 i.castSucc, fun w => ?_⟩
      apply eq_sub_iff_add_eq.mpr
      rw [← hxs.2 w, Fin.sum_univ_castSucc]
    refine iInf_le_of_le (y,z) (iInf_le_of_le ⟨hy, hz, fun w => sub_add_cancel (X w) (z w)⟩ ?_)
    rw [Fin.sum_univ_castSucc, EReal.coe_add]
    apply add_le_add
    · refine iInf_le_of_le ys (iInf_le_of_le hys ?_)
      exact le_rfl
    · exact le_rfl

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (_hP : IsAtomless P)
    (n : ℕ) (_hn : 1 ≤ n) (αs : Fin (n + 1) → ℝ) (_hα : ∀ i, 0 < αs i) (_hsum : ∑ i, αs i < 1)
    (Λs : Fin (n + 1) → Side) (X : Ω → ℝ) (hX : X ∈ (L0 : Set (Ω → ℝ))) :
    infConv L0 (fun i => VaRS P (Λs i) (αs i)) X =
      infConv2E L0
        (infConv L0 (fun i : Fin n => VaRS P (Λs i.castSucc) (αs i.castSucc)))
        (VaRS P (Λs (Fin.last n)) (αs (Fin.last n))) X :=
  splitLast n (fun i => VaRS P (Λs i) (αs i)) X hX
