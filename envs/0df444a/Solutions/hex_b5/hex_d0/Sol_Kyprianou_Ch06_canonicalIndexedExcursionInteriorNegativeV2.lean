-- Prove2me | solution 1 for Kyprianou.Ch06.canonicalIndexedExcursionInteriorNegativeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:48:07.01796+00:00
-- url     : https://prove2.me/submissions/e2a28fa8-6366-4d5f-a5c8-682aed09a808

import Theorems.hex_ac.hex_85.Thm_Kyprianou_Ch06_Bridges_noContactStrictBelowBaselineV2
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Theorems.hex_d5.hex_1f.Thm_Kyprianou_Ch06_Bridges_inverseClockPlateauLevelV2
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open ProbabilityTheory Set
open Kyprianou.Ch06

/-- Strict negativity inside indexed excursions. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ∀ᵐ omega ∂P, ∀ s : NNReal, ∀ z : ExcursionMarkDataV2,
      indexedExcursionDataV2 X L s omega = some z →
      ∀ r : NNReal, 0 < r → (r : WithTop NNReal) < z.2.1 → z.1 r < 0 := by
  filter_upwards [hX.2.2.2.2, hLocal.2.2.2.1] with w hw hl
  have hcad : IsCadlag (fun t : NNReal => X t w) := by
    intro t
    obtain ⟨hr, hleft⟩ := hw t
    refine ⟨hr, ?_⟩
    rcases hleft with ht | ⟨y, hy⟩
    · subst t
      exact ⟨0, by simp⟩
    · exact ⟨y, hy⟩
  have hbound (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    simpa only [one_mul] using
      Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun u => X u w) hcad 1 t
  intro s z hz
  unfold indexedExcursionDataV2 at hz
  dsimp only at hz
  split at hz
  next hab =>
    injection hz with he
    subst z
    dsimp only
    intro r hr hrlife
    let a := excursionInverseClockLeftV2 L s w
    let b := excursionInverseClockV2 L s w
    have hane : a ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hab le_top)
    obtain ⟨a0, ha0⟩ := WithTop.ne_top_iff_exists.mp hane
    have hstart : a.untopD 0 = a0 := by rw [← ha0, WithTop.untopD_coe]
    have hab' : a < b := hab
    have hrl : (r : WithTop NNReal) <
        (if b = ⊤ then ⊤ else ((b.untopD 0 - a.untopD 0 : NNReal) : WithTop NNReal)) :=
      hrlife
    have hright : ((a0+r : NNReal) : WithTop NNReal) < b := by
      by_cases hb : b = ⊤
      · rw [hb]; exact WithTop.coe_lt_top _
      · obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp hb
        have hab0 : a0 < b0 := by
          rw [← ha0, ← hb0] at hab'
          exact WithTop.coe_lt_coe.mp hab'
        rw [if_neg hb, hstart, ← hb0, WithTop.untopD_coe] at hrl
        have hsum := add_lt_add_left (WithTop.coe_lt_coe.mp hrl) a0
        rw [tsub_add_cancel_of_le hab0.le] at hsum
        rw [← hb0]
        exact WithTop.coe_lt_coe.mpr (by simpa only [add_comm] using hsum)
    have hNo (v : NNReal) (hav : a0 < v) (hvr : v ≤ a0+r) :
        X v w ≠ runningMaximum X v w := by
      obtain ⟨l, hal, hlv⟩ := exists_between hav
      have hvb : (v : WithTop NNReal) < b :=
        (WithTop.coe_le_coe.mpr hvr).trans_lt hright
      obtain ⟨u, hvu, hub⟩ : ∃ u : NNReal, v < u ∧ (u : WithTop NNReal) < b := by
        by_cases hb : b = ⊤
        · exact ⟨v+1, lt_add_of_pos_right v zero_lt_one,
            by rw [hb]; exact WithTop.coe_lt_top _⟩
        · obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp hb
          have hvb0 := WithTop.coe_lt_coe.mp (hb0 ▸ hvb)
          obtain ⟨u, hvu, hub⟩ := exists_between hvb0
          exact ⟨u, hvu, hb0.symm ▸ WithTop.coe_lt_coe.mpr hub⟩
      have hal' : a < (l : WithTop NNReal) := by
        rw [← ha0]; exact WithTop.coe_lt_coe.mpr hal
      have hlb : (l : WithTop NNReal) < b :=
        (WithTop.coe_lt_coe.mpr hlv).trans hvb
      have hau : a < (u : WithTop NNReal) := hal'.trans
        (WithTop.coe_lt_coe.mpr (hlv.trans hvu))
      exact Bridges.clockPlateauInteriorNoContactV2 X L w l v u s hlv hvu
        ⟨Bridges.inverseClockPlateauLevelV2 L w s l hl.2.1 hal' hlb,
          Bridges.inverseClockPlateauLevelV2 L w s u hl.2.1 hau hub⟩ hl.2.2
    have hbelow := Bridges.noContactStrictBelowBaselineV2 X w a0 (a0+r)
      (lt_add_of_pos_right _ hr) (fun t => (hw t).1) hbound hNo
    have hcut : ¬ ((if b = ⊤ then ⊤ else
        ((b.untopD 0 - a.untopD 0 : NNReal) : WithTop NNReal)) ≠ ⊤ ∧
        (if b = ⊤ then ⊤ else
        ((b.untopD 0 - a.untopD 0 : NNReal) : WithTop NNReal)).untopD 0 ≤ r) := by
      intro hc
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hc.1
      rw [← hu, WithTop.untopD_coe] at hc
      rw [← hu] at hrl
      exact (not_lt_of_ge hc.2) (WithTop.coe_lt_coe.mp hrl)
    change (if (if b = ⊤ then ⊤ else
        ((b.untopD 0 - a.untopD 0 : NNReal) : WithTop NNReal)) ≠ ⊤ ∧
        (if b = ⊤ then ⊤ else
        ((b.untopD 0 - a.untopD 0 : NNReal) : WithTop NNReal)).untopD 0 ≤ r then
        runningMaximum X (b.untopD 0) w - runningMaximum X (a.untopD 0) w
      else X (a.untopD 0+r) w - runningMaximum X (a.untopD 0) w) < 0
    rw [if_neg hcut, hstart]
    exact sub_neg.mpr hbelow
  next => contradiction
