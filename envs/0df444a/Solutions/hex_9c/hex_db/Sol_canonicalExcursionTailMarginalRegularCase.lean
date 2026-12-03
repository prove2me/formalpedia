-- Prove2me | solution 1 for canonicalExcursionTailMarginalRegularCase
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T22:27:21.788368+00:00
-- url     : https://prove2.me/submissions/f2cf3998-3b9a-4b66-9cf2-b1f15d568d69
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
import Theorems.hex_0a.hex_11.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalConfigurationMeasurableV2
import Theorems.hex_2c.hex_33.Thm_regularExcursionInverseStoppedContactV6
import Theorems.hex_d4.hex_6a.Thm_canonicalStateFromOriginalTripleV3
import Theorems.hex_68.hex_c1.Thm_Kyprianou_Ch06_canonicalIndexedExcursionDataValidV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_46.hex_be.Thm_canonicalExcursionTraceTestMeasurableV7
import Theorems.hex_60.hex_78.Thm_regularExcursionCanonicalShiftGeometryV7
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set Kyprianou.Ch06.Bridges
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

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
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hRegular : IsRegularFor P X 0 (Set.Ici (0 : Real))) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 ×
        Measure (NNReal × ExcursionMarkV2) :=
      fun w => (life w, term w, config w)
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else
        (((life w).untopD 0 - s : NNReal) : WithTop NNReal),
        term w,
        ((config w).restrict
          {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1 - s, a.2)))
    ∀ (s : NNReal)
      (B : Set (WithTop NNReal × Option ExcursionMarkV2 ×
        Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet B →
      P {w | (s : WithTop NNReal) < life w ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w} *
          P {w | actual w ∈ B} := by
  dsimp only
  intro s B hB
  obtain ⟨hStop, hSurv, hContact⟩ :=
    regularExcursionInverseStoppedContactV6 P X F L hX hLocal hComplete hAdapted
      hIndependentOfPast hRegular s
  obtain ⟨C, hC, hTrace⟩ := canonicalExcursionTraceTestMeasurableV7 B hB
  have hCad (w : Omega) (hx : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ a, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds a)))
      (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hx r).1) (fun r => by
        rcases (hx r).2 with h | h
        · subst r
          exact ⟨X 0 w,by simp⟩
        · exact h) t
    exact ⟨b,fun y ⟨r,hr,hey⟩ => hey ▸ hb ⟨⟨r,hr⟩,rfl⟩⟩
  have hOriginal : ∀ᵐ w ∂P, OriginalLocalTimeTriple X L w ∈ C ↔
      (totalLocalTimeV2 L w, terminalExcursionV2 X L w,
        preterminalExcursionConfigurationV2 X L w) ∈ B := by
    filter_upwards [hX.2.1, hX.2.2.2.2, hLocal.2.2.2.1,
      hLocal.2.2.2.2.2.2.1 hRegular,
      Kyprianou.Ch06.canonicalIndexedExcursionDataValidV2 P X F L hX hLocal hComplete
        hAdapted hIndependentOfPast] with w h0 hx hd hr hv
    have h := hTrace (OriginalLocalTimeTriple X L w) (by
      refine ⟨h0,fun t => (hx t).1,hCad w hx,?_,?_⟩
      · simpa only [OriginalLocalTimeTriple,hr.2,tsub_zero] using hd.2.1
      · intro s z hz
        apply hv s z
        have he : indexedExcursionDataV2 X L s w =
            indexedExcursionDataV2 (fun t (_ : Unit) => X t w) (fun t (_ : Unit) => L t w) s () := rfl
        rw [he]
        simpa only [OriginalLocalTimeTriple,hr.2,tsub_zero] using hz)
    rw [canonicalStateFromOriginalTripleV3 X L w hr.2] at h
    exact h.symm
  have hShift : ∀ᵐ w ∂P, (s : WithTop NNReal) < totalLocalTimeV2 L w →
      (ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w ∈ C ↔
      ((if totalLocalTimeV2 L w = ⊤ then ⊤ else
          (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal)),
          terminalExcursionV2 X L w,
          ((preterminalExcursionConfigurationV2 X L w).restrict
            {a : NNReal × ExcursionMarkV2 | s < a.1}).map
            (fun a => (a.1 - s, a.2))) ∈ B) := by
    filter_upwards [hSurv, hX.2.2.2.2, hLocal.2.2.2.1,
      regularExcursionCanonicalShiftGeometryV7 P X F L hX hLocal hComplete hAdapted
        hIndependentOfPast hRegular s] with w hs hx hd hg hLive
    obtain ⟨hv,hEq⟩ := hg hLive
    have hf := hs.mpr hLive
    let T : NNReal := (excursionInverseClockV2 L s w).untopD 0
    let g := ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w
    have hXg (t : NNReal) : (g t).1 = X (T+t) w - X T w := by simp [g,ShiftedLocalTimeTriple,hf,T]
    have hLg (t : NNReal) : (g t).2.2 = L (T+t) w - L T w := by simp [g,ShiftedLocalTimeTriple,hf,T]
    have h := hTrace g (by
      refine ⟨?_,?_,?_,?_,hv⟩
      · simp [hXg]
      · intro t
        simp only [hXg]
        apply ContinuousWithinAt.sub _ continuousWithinAt_const
        exact ((hx (T+t)).1).comp (continuousWithinAt_const.add continuousWithinAt_id)
          (fun u hu => add_le_add_right hu T)
      · intro t
        obtain ⟨b,hb⟩ := hCad w hx (T+t)
        refine ⟨b-X T w,?_⟩
        rintro _ ⟨u,hu,rfl⟩
        change (g u).1 ≤ b - X T w
        rw [hXg]
        exact sub_le_sub_right (hb ⟨T+u,⟨zero_le,add_le_add_right hu.2 T⟩,rfl⟩) _
      · intro u v huv
        change (g u).2.2 ≤ (g v).2.2
        rw [hLg,hLg]
        exact tsub_le_tsub_right (hd.2.1 (add_le_add_right huv T)) _)
    rw [hEq] at h
    exact h.symm
  have hReg : LocalTimeRegeneration P F X L := hLocal.2.2.2.2.2.1
  let T := excursionInverseClockV2 L s
  have hUniv : @MeasurableSet Omega (InformationAtStop F T) Set.univ :=
    MeasurableSet.univ
  have h := hReg T hStop hContact Set.univ hUniv C hC
  have hL : P {w | T w ≠ ⊤ ∧ w ∈ (Set.univ : Set Omega) ∧
        ShiftedLocalTimeTriple X L T w ∈ C} =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
        ((if totalLocalTimeV2 L w = ⊤ then ⊤ else
          (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal)),
          terminalExcursionV2 X L w,
          ((preterminalExcursionConfigurationV2 X L w).restrict
            {a : NNReal × ExcursionMarkV2 | s < a.1}).map
            (fun a => (a.1 - s, a.2))) ∈ B} := by
    apply measure_congr
    filter_upwards [hSurv,hShift] with w hw ht
    apply propext
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    change (T w ≠ ⊤ ∧ _) ↔ _
    rw [show T w ≠ ⊤ ↔ _ from hw]
    constructor
    · rintro ⟨hs,hb⟩
      exact ⟨hs, (ht hs).mp hb⟩
    · rintro ⟨hs,hb⟩
      exact ⟨hs, (ht hs).mpr hb⟩
  have hS : P {w | T w ≠ ⊤ ∧ w ∈ (Set.univ : Set Omega)} =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w} := by
    apply measure_congr
    filter_upwards [hSurv] with w hw
    apply propext
    simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true]
    exact hw
  have hR : P {w | OriginalLocalTimeTriple X L w ∈ C} =
      P {w | (totalLocalTimeV2 L w,terminalExcursionV2 X L w,
        preterminalExcursionConfigurationV2 X L w) ∈ B} := by
    apply measure_congr
    filter_upwards [hOriginal] with w hw
    exact propext hw
  rw [hL,hS,hR] at h
  exact h
