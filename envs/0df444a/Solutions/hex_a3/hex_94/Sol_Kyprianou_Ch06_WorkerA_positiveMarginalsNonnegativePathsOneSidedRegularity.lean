-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.positiveMarginalsNonnegativePathsOneSidedRegularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:36:02.958783+00:00
-- url     : https://prove2.me/submissions/0db82058-1326-4f7b-b89a-3f77e06535ae

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Immediate entrance is equivalent to arbitrarily early strictly positive hits. -/
theorem entrance_zero_iff_early {Omega : Type} (X : NNReal → Omega → Real)
    (w : Omega) (B : Set Real) :
    firstEntranceTime X 0 B w = 0 ↔
      ∀ r : NNReal, 0 < r → ∃ t : NNReal, 0 < t ∧ t < r ∧ X t w ∈ B := by
  constructor
  · intro hz r hr
    by_contra! h
    have hl : (r : WithTop NNReal) ≤ firstEntranceTime X 0 B w := by
      apply le_sInf
      rintro _ ⟨t, ⟨ht, hB⟩, rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! ht'
      exact h t ht ht' (by simpa only [zero_add] using hB)
    rw [hz] at hl
    exact (not_le_of_gt hr) (WithTop.coe_le_coe.mp hl)
  · intro h
    apply le_antisymm
    · by_contra! hb
      obtain ⟨v, hv, hvq⟩ := exists_between hb
      have hvt : v ≠ ⊤ := ne_of_lt (hvq.trans_le le_top)
      obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hvt
      have hr : 0 < r := WithTop.coe_lt_coe.mp hv
      obtain ⟨t, ht, htr, hB⟩ := h r hr
      have hle : firstEntranceTime X 0 B w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t, ⟨ht, by simpa only [zero_add] using hB⟩, rfl⟩
      exact (not_le_of_gt (WithTop.coe_lt_coe.mpr htr |>.trans hvq)) hle
    · exact bot_le


/-- Strictly positive marginals and nonnegative paths give the required one-sided regularity. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hpos : ∀ t : NNReal, 0 < t → ∀ᵐ w ∂P, 0 < X t w)
    (hnon : ∀ᵐ w ∂P, ∀ t, 0 ≤ X t w) :
    IsRegularFor P X 0 (Ioi 0) ∧ IsIrregularFor P X 0 (Iio 0) := by
  let r (n : Nat) : NNReal := 1 / ((n : NNReal)+1)
  have hr (n : Nat) : 0 < r n := by dsimp [r]; positivity
  have hae : ∀ᵐ w ∂P, ∀ n : Nat, 0 < X (r n) w :=
    ae_all_iff.mpr fun n => hpos (r n) (hr n)
  have hreg : ∀ᵐ w ∂P, firstEntranceTime X 0 (Ioi 0) w = 0 := by
    filter_upwards [hae] with w hw
    apply (entrance_zero_iff_early X w (Ioi 0)).mpr
    intro t ht
    obtain ⟨n,hn⟩ : ∃ n : Nat, r n < t := exists_nat_one_div_lt ht
    exact ⟨r n,hr n,hn,hw n⟩
  constructor
  · unfold IsRegularFor
    have he : {w | firstEntranceTime X 0 (Ioi 0) w = 0} =ᵐ[P] univ := by
      filter_upwards [hreg] with w hw
      apply propext
      change (firstEntranceTime X 0 (Ioi 0) w = 0) ↔ True
      simp only [hw,iff_true]
    rw [measure_congr he,measure_univ]
  · unfold IsIrregularFor
    have he : {w | firstEntranceTime X 0 (Iio 0) w = 0} =ᵐ[P] (∅ : Set Omega) := by
      filter_upwards [hnon] with w hw
      apply propext
      change (firstEntranceTime X 0 (Iio 0) w = 0) ↔ False
      rw [entrance_zero_iff_early]
      simp only [iff_false]
      intro h
      obtain ⟨t,_,_,ht⟩ := h 1 zero_lt_one
      exact (not_lt_of_ge (hw t)) ht
    rw [measure_congr he,measure_empty]
