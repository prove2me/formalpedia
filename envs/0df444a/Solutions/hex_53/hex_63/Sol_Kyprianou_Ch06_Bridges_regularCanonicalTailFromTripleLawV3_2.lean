-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.regularCanonicalTailFromTripleLawV3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T07:14:28.496204+00:00
-- url     : https://prove2.me/submissions/a28fc77a-e061-4b32-a7ba-c8962c791a1d

import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8b.hex_e7.Thm_shiftedTailSurvivalContactV5
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_2c.hex_33.Thm_regularExcursionInverseStoppedContactV6
import Theorems.hex_68.hex_c1.Thm_Kyprianou_Ch06_canonicalIndexedExcursionDataValidV2
import Theorems.hex_b7.hex_5f.Thm_Kyprianou_Ch06_Bridges_inverseClockTranslationAtAttainedLevelV2
import Theorems.hex_d8.hex_a6.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionDataTranslationAtContactV2
import Theorems.hex_01.hex_d5.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeTranslationAtAttainedLevelV2
import Theorems.hex_cf.hex_e7.Thm_Kyprianou_Ch06_Bridges_terminalExcursionTranslationAtSurvivingContactV2
import Theorems.hex_4a.hex_93.Thm_Kyprianou_Ch06_Bridges_canonicalPreterminalConfigurationTranslationV2
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_46.hex_be.Thm_canonicalExcursionTraceTestMeasurableV7
import Theorems.hex_d4.hex_6a.Thm_canonicalStateFromOriginalTripleV3
open MeasureTheory Filter Kyprianou.Ch06 Kyprianou.Ch06.Bridges Set
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem conditionedTailStopContactV8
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
    (hContinuous : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0) :
    ∀ s : NNReal,
      IsStopTime F (excursionInverseClockV2 L s) ∧
      (∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ ↔
        (s : WithTop NNReal) < totalLocalTimeV2 L w) ∧
      P {w | excursionInverseClockV2 L s w ≠ ⊤ ∧
        X ((excursionInverseClockV2 L s w).untopD 0) w ≠
          runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w} = 0 := by
  intro s
  have hR := hContinuous
  have hD := hLocal.2.2.2.1
  refine ⟨(inverseLocalTimeStoppingTimesComplete P F X L hLocal hComplete s).1, ?_, ?_⟩
  · filter_upwards [hR,hD] with w hr hd
    constructor
    · exact fun h => (shiftedTailSurvivalContactV5 L s w hr.1 hd.2.1 hr.2 h).1
    · intro hs
      unfold totalLocalTimeV2 at hs
      obtain ⟨u,hu⟩ := lt_iSup_iff.mp hs
      have hl : excursionInverseClockV2 L s w ≤ (u : WithTop NNReal) :=
        sInf_le ⟨u,WithTop.coe_lt_coe.mp hu,rfl⟩
      exact ne_top_of_le_ne_top WithTop.coe_ne_top hl
  · have he : ∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ →
        X ((excursionInverseClockV2 L s w).untopD 0) w =
          runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w := by
      filter_upwards [hR,hD,hX.2.2.2.2] with w hr hd hx hfin
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hU : inverseLocalTime L s w = (u : WithTop NNReal) := hu.symm
      have hLevel := (shiftedTailSurvivalContactV5 L s w hr.1 hd.2.1 hr.2 hfin).2
      rw [← hu, WithTop.untopD_coe] at hLevel ⊢
      have hBound (t : NNReal) : BddAbove ((fun r => X r w) '' Icc 0 t) := by
        obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
          (fun r => X r w) (fun r => (hx r).1) (fun r => by
            rcases (hx r).2 with h | h
            · subst r
              exact ⟨X 0 w,by simp⟩
            · exact h) t
        exact ⟨b,fun y ⟨r,hr,hey⟩ => hey ▸ hb ⟨⟨r,hr⟩,rfl⟩⟩
      exact Kyprianou.Ch06.WorkerC.continuousInverseContact X L w
        (fun t => (hx t).1) hBound hd.2.1 hd.2.2 s u hU hLevel
    apply measure_mono_null _ (ae_iff.mp he)
    intro w hw h
    exact hw.2 (h hw.1)

private theorem conditionedTailGeometryV8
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
    (hContinuous : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0) :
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
    ∀ s : NNReal, ∀ᵐ w ∂P, (s : WithTop NNReal) < life w →
      let g := ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w
      (∀ r z, indexedExcursionDataV2 (fun t (_ : Unit) => (g t).1)
        (fun t (_ : Unit) => (g t).2.2) r () = some z → ValidExcursionMarkV2 z) ∧
      canonicalStateFromTripleV3 g = tail s w := by
  dsimp only
  intro s
  obtain ⟨_,hs,hbad⟩ := conditionedTailStopContactV8 P X F L hX hLocal
    hComplete hAdapted hIndependentOfPast hContinuous s
  have hc : ∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ →
      X ((excursionInverseClockV2 L s w).untopD 0) w =
        runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w := by
    rw [ae_iff]
    simpa only [Classical.not_imp] using hbad
  filter_upwards [hs,hc,hX.2.2.2.2,hLocal.2.2.2.1,
    hContinuous,
    Kyprianou.Ch06.canonicalIndexedExcursionDataValidV2 P X F L hX hLocal
      hComplete hAdapted hIndependentOfPast] with w hs hc hx hd hr hv
  intro hlive
  have hf := hs.mpr hlive
  let T := (excursionInverseClockV2 L s w).untopD 0
  let g := ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w
  let Y : NNReal → Unit → ℝ := fun t _ => X (T+t) w-X T w
  let K : NNReal → Unit → NNReal := fun t _ => L (T+t) w-L T w
  let Y' : NNReal → Omega → ℝ := fun t z => X (T+t) z-X T z
  let K' : NNReal → Omega → NNReal := fun t z => L (T+t) z-L T z
  have hm := hd.2.1
  have hT : L T w = s := (shiftedTailSurvivalContactV5 L s w hr.1 hm hr.2 hf).2
  have hC : X T w = runningMaximum X T w := hc hf
  have hB (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hx r).1) (fun r => by
        rcases (hx r).2 with h | h
        · subst r
          exact ⟨X 0 w,by simp⟩
        · exact h) t
    exact ⟨b,fun y ⟨r,hh,hey⟩ => hey ▸ hb ⟨⟨r,hh⟩,rfl⟩⟩
  have hG1 : (fun t (_ : Unit) => (g t).1) = Y := by
    funext t z
    simp [g,ShiftedLocalTimeTriple,hf,Y,T]
  have hG2 : (fun t (_ : Unit) => (g t).2.2) = K := by
    funext t z
    simp [g,ShiftedLocalTimeTriple,hf,K,T]
  have hh : excursionInverseClockV2 L s w = (T : WithTop NNReal) := by
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hf
    dsimp only [T]
    rw [← ht, WithTop.untopD_coe]
  have hk0 : excursionInverseClockV2 K 0 () = 0 := by
    have h := Bridges.inverseClockTranslationAtAttainedLevelV2 L w T s 0 hm hT
    change excursionInverseClockV2 L (s+0) w =
      (T : WithTop NNReal) + excursionInverseClockV2 K 0 () at h
    rw [add_zero,hh] at h
    have hh' : (T : WithTop NNReal) + 0 = _ := (add_zero _).trans h
    exact ((WithTop.add_right_inj WithTop.coe_ne_top).mp (by simpa only [add_comm] using hh')).symm
  change (∀ r z, indexedExcursionDataV2 (fun t (_ : Unit) => (g t).1)
      (fun t (_ : Unit) => (g t).2.2) r () = some z → _) ∧ _
  rw [hG1,hG2]
  constructor
  · intro r z hz
    by_cases h0 : r = 0
    · subst r
      unfold indexedExcursionDataV2 at hz
      simp only [hk0] at hz
      have he : (none : Option ExcursionMarkDataV2) = some z := by
        simpa only [if_neg (not_lt_of_ge (show (0 : WithTop NNReal) ≤
          excursionInverseClockLeftV2 K 0 () from bot_le))] using hz
      cases he
    · apply hv (s+r) z
      rw [Bridges.canonicalExcursionDataTranslationAtContactV2 X L w T s r hm hT
        (pos_iff_ne_zero.mpr h0) hB hC]
      exact hz
  · change canonicalStateFromTripleV3 g = _
    have hState : canonicalStateFromTripleV3 g =
        (totalLocalTimeV2 K (), terminalExcursionV2 Y K (),
          preterminalExcursionConfigurationV2 Y K ()) := by
      unfold canonicalStateFromTripleV3
      rw [hG1,hG2]
    rw [hState]
    have hul := Bridges.totalLocalTimeTranslationAtAttainedLevelV2 L w T s hm hT
    change totalLocalTimeV2 L w = (s : WithTop NNReal) + totalLocalTimeV2 K () at hul
    have hl : totalLocalTimeV2 K () = if totalLocalTimeV2 L w = ⊤ then ⊤ else
        (((totalLocalTimeV2 L w).untopD 0-s : NNReal) : WithTop NNReal) := by
      by_cases hh : totalLocalTimeV2 K () = ⊤
      · rw [hh,WithTop.add_top] at hul
        rw [hh,hul,if_pos rfl]
      · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hh
        rw [← hv,← WithTop.coe_add] at hul
        rw [← hv,hul]
        rw [if_neg WithTop.coe_ne_top, WithTop.untopD_coe, add_comm s v, add_tsub_cancel_right]
    have ht : terminalExcursionV2 Y K () = terminalExcursionV2 X L w :=
      (Bridges.terminalExcursionTranslationAtSurvivingContactV2 X L w T s hm hT hB hC hlive).symm
    let E := NNReal × ExcursionMarkV2
    let f : E → E := fun a => (s+a.1,a.2)
    let j : E → E := fun a => (a.1-s,a.2)
    have hmf : Measurable f := (measurable_const.add measurable_fst).prodMk measurable_snd
    have hmj : Measurable j := (measurable_fst.sub measurable_const).prodMk measurable_snd
    have hcfg : (preterminalExcursionConfigurationV2 X L w).restrict
        {a | s < a.1} = (preterminalExcursionConfigurationV2 Y K ()).map f :=
      Bridges.canonicalPreterminalConfigurationTranslationV2 X L w T s hm hT hB hC
    have hjf : j ∘ f = id := by
      funext a
      simp [f,j, Function.comp_def,add_tsub_cancel_left]
    have hcfg' : preterminalExcursionConfigurationV2 Y K () =
        ((preterminalExcursionConfigurationV2 X L w).restrict {a | s < a.1}).map j := by
      rw [hcfg,Measure.map_map hmj hmf,hjf,Measure.map_id]
    exact congrArg₂ Prod.mk hl (congrArg₂ Prod.mk ht hcfg')


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i})
    (hRegular : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (hMesh : ∀ s : NNReal, ∀ᵐ w ∂P, Tendsto (fun n : Nat => excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w) atTop (nhds (excursionInverseClockV2 L s w)))
    (s : NNReal) (H : Set Omega)
    (hH : MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)] H)
    (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hB : MeasurableSet B)
    (hPathLaw : ∀ C : Set (NNReal -> Real × Real × NNReal), MeasurableSet C ->
      P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤ ∧
        ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w ∈ C} =
      P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤} *
        P {w | OriginalLocalTimeTriple X L w ∈ C}) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual (w : Omega) := (life w, term w, config w)
    let tail (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal), term w,
        ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)) )
    P {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail w ∈ B} =
      P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} * P {w | actual w ∈ B} := by
  dsimp only
  obtain ⟨hStop, hSurv, hContact⟩ :=
    conditionedTailStopContactV8 P X F L hX hLocal hComplete hAdapted
      hIndependentOfPast hRegular s
  obtain ⟨C, hC, hTrace⟩ := _root_.canonicalExcursionTraceTestMeasurableV7 B hB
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
      hRegular,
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
      conditionedTailGeometryV8 P X F L hX hLocal hComplete hAdapted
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
  let T := excursionInverseClockV2 L s
  have h := hPathLaw C hC
  have hL : P {w | w ∈ H ∧ T w ≠ ⊤ ∧
        ShiftedLocalTimeTriple X L T w ∈ C} =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧ w ∈ H ∧
        ((if totalLocalTimeV2 L w = ⊤ then ⊤ else
          (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal)),
          terminalExcursionV2 X L w,
          ((preterminalExcursionConfigurationV2 X L w).restrict
            {a : NNReal × ExcursionMarkV2 | s < a.1}).map
            (fun a => (a.1 - s, a.2))) ∈ B} := by
    apply measure_congr
    filter_upwards [hSurv,hShift] with w hw ht
    apply propext
    change (w ∈ H ∧ T w ≠ ⊤ ∧ ShiftedLocalTimeTriple X L T w ∈ C) ↔ _
    rw [show T w ≠ ⊤ ↔ _ from hw]
    constructor
    · rintro ⟨hh,hs,hb⟩
      exact ⟨hs, hh, (ht hs).mp hb⟩
    · rintro ⟨hs,hh,hb⟩
      exact ⟨hh, hs, (ht hs).mpr hb⟩
  have hS : P {w | w ∈ H ∧ T w ≠ ⊤} =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧ w ∈ H} := by
    apply measure_congr
    filter_upwards [hSurv] with w hw
    apply propext
    change (w ∈ H ∧ T w ≠ ⊤) ↔ _
    rw [show T w ≠ ⊤ ↔ _ from hw]
    exact and_comm
  have hR : P {w | OriginalLocalTimeTriple X L w ∈ C} =
      P {w | (totalLocalTimeV2 L w,terminalExcursionV2 X L w,
        preterminalExcursionConfigurationV2 X L w) ∈ B} := by
    apply measure_congr
    filter_upwards [hOriginal] with w hw
    exact propext hw
  rw [hL,hS,hR] at h
  exact h

