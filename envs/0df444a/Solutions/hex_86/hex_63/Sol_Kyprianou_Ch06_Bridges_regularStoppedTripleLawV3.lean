-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.regularStoppedTripleLawV3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T17:25:15.597493+00:00
-- url     : https://prove2.me/submissions/5d5d4150-e54e-4861-a61b-afab1b1ed96f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_27.hex_24.Thm_Kyprianou_Ch06_WorkerC3_shiftedTripleConvergenceAlongContactStops
import Theorems.hex_38.hex_a6.Thm_Kyprianou_Ch06_WorkerC3_stopTimeMeasurableInFiltration
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_60.hex_4a.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockValueContinuousV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_a7.hex_8b.Thm_Kyprianou_Ch06_WorkerC_localTimeRegenerationFromContactApproximation
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
open Kyprianou.Ch06.Bridges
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
    (hH : MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)] H) :
    ∀ C : Set (NNReal -> Real × Real × NNReal), MeasurableSet C ->
      P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤ ∧
        ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w ∈ C} =
      P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤} *
        P {w | OriginalLocalTimeTriple X L w ∈ C} := by
  classical
  have hFil : IsFiltration F := hLocal.1
  have hRight : IsRightContinuousFiltration F := hLocal.2.1
  have hLmeas : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t) :=
    fun t => hLocal.2.2.1 t
  have hReg : LocalTimeRegeneration P F X L := hLocal.2.2.2.2.2.1
  have hRegularClock := hRegular
  have hMeshAtS := hMesh s
  have hMono : ∀ᵐ w ∂P, Monotone (fun t => L t w) :=
    hLocal.2.2.2.1.mono (fun w hw => hw.2.1)
  obtain ⟨G, hGmeas, hGstop, hGvalue⟩ :=
    WorkerC.inverseClockStopVersionWithoutCompleteness F hFil hRight L hLmeas
  let R (n : Nat) (w : Omega) := G (s + 1 / ((n : NNReal) + 1), w)
  have hR (n : Nat) : IsStopTime F (R n) := by
    simpa [R] using hGstop (s + 1 / ((n : NNReal) + 1))
  have hRvalue (n : Nat) : ∀ᵐ w ∂P,
      R n w = excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w := by
    filter_upwards [hMono] with w hw
    simpa [R, excursionInverseClockV2, inverseLocalTime] using
      hGvalue w hw (s + 1 / ((n : NNReal) + 1))
  have hClockPath : ∀ᵐ w ∂P,
      Continuous (fun t => L t w) ∧ Monotone (fun t => L t w) ∧
        L 0 w = 0 ∧ HasLocalTimeSupportAtMaximum X L w := by
    filter_upwards [hRegular, hLocal.2.2.2.1] with w hw hloc
    exact ⟨hw.1, hloc.2.1, hw.2, hloc.2.2⟩
  have hContinuousLocal : IsContinuousLocalTimeAtMaximum P F X L :=
    ⟨hFil, hLmeas, hClockPath, hLocal.2.2.2.2.1, hReg⟩
  let T (w : Omega) := excursionInverseClockV2 L s w
  have hT : IsStopTime F T := by
    intro t
    let E : Set Omega := {w | T w ≤ (t : WithTop NNReal)}
    let Gt : Set Omega := {w | G (s, w) ≤ (t : WithTop NNReal)}
    have hEq : E =ᵐ[P] Gt := by
      filter_upwards [hMono] with w hw
      change (excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)) =
        (G (s, w) ≤ (t : WithTop NNReal))
      have hval : excursionInverseClockV2 L s w = G (s, w) := by
        simpa [excursionInverseClockV2, inverseLocalTime] using (hGvalue w hw s).symm
      exact congrArg (fun q : WithTop NNReal => q ≤ (t : WithTop NNReal)) hval
    let N : Set Omega := E \ Gt ∪ Gt \ E
    have hNae : ∀ᵐ w ∂P, w ∉ N := by
      filter_upwards [hEq] with w hw
      have hiff : E w ↔ Gt w := Iff.of_eq hw
      change ¬ ((w ∈ E ∧ w ∉ Gt) ∨ (w ∈ Gt ∧ w ∉ E))
      rintro (⟨hE, hnotG⟩ | ⟨hG, hnotE⟩)
      · exact hnotG (hiff.mp hE)
      · exact hnotE (hiff.mpr hG)
    have hDiff : P N = 0 := by simpa using (ae_iff.mp hNae)
    have hNmeas : MeasurableSet[F t] N := hComplete t N hDiff
    have hEnull : P (E ∩ N) = 0 := by
      apply measure_mono_null (by intro w hw; exact hw.2)
      exact hDiff
    have hEpart : MeasurableSet[F t] (E ∩ N) := hComplete t _ hEnull
    have hGpart : MeasurableSet[F t] (Gt ∩ Nᶜ) := (hGstop s t).inter hNmeas.compl
    have hset : E = (E ∩ N) ∪ (Gt ∩ Nᶜ) := by
      ext w
      constructor
      · intro hE
        by_cases hN : w ∈ N
        · exact Or.inl ⟨hE, hN⟩
        · right
          refine ⟨?_, hN⟩
          by_contra hG
          exact hN (Or.inl ⟨hE, hG⟩)
      · intro hRight
        rcases hRight with hLeft | hShift
        · exact hLeft.1
        · have hG : w ∈ Gt := hShift.1
          have hN : w ∉ N := hShift.2
          by_cases hE : w ∈ E
          · exact hE
          · exact False.elim (hN (Or.inr ⟨hG, hE⟩))
    change MeasurableSet[F t] E
    rw [hset]
    exact hEpart.union hGpart
  have hTvalue : ∀ᵐ w ∂P, T w = excursionInverseClockV2 L s w := by
    filter_upwards with w
    rfl
  have hInvMono (r q : NNReal) (w : Omega) (hrq : r ≤ q) :
      excursionInverseClockV2 L r w ≤ excursionInverseClockV2 L q w := by
    change sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | r < L t w}) ≤
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | q < L t w})
    apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    apply sInf_le
    exact ⟨t, lt_of_le_of_lt hrq ht, rfl⟩
  have hLe : ∀ᵐ w ∂P, ∀ n, T w ≤ R n w := by
    filter_upwards [hMono] with w hw
    intro n
    change excursionInverseClockV2 L s w ≤ G (s + 1 / ((n : NNReal) + 1), w)
    rw [hGvalue w hw (s + 1 / ((n : NNReal) + 1))]
    apply hInvMono
    exact le_add_of_nonneg_right (by positivity)
  have hRall : ∀ᵐ w ∂P, ∀ n,
      R n w = excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w :=
    ae_all_iff.mpr hRvalue
  have hLim : ∀ᵐ w ∂P, Tendsto (fun n => R n w) atTop (nhds (T w)) := by
    filter_upwards [hRall, hTvalue, hMeshAtS] with w hRn hTval hmesh
    rw [hTval]
    exact hmesh.congr' (Filter.Eventually.of_forall fun n => (hRn n).symm)
  have hTmeas : Measurable T :=
    WorkerC3.stopTimeMeasurableInFiltration F hFil T hT
  have hRmeas (n : Nat) : Measurable (R n) :=
    WorkerC3.stopTimeMeasurableInFiltration F hFil (R n) (hR n)
  have hXpath : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ x, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds x)) :=
    hX.2.2.2.2
  have hXbounded : ∀ᵐ w ∂P, ∀ t,
      BddAbove ((fun u => X u w) '' Icc 0 t) := by
    filter_upwards [hXpath] with w hw
    intro t
    have hBound := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hw u).1)
      (fun u => by
        rcases (hw u).2 with hu | hu
        · subst u
          exact ⟨0, by simp⟩
        · exact hu) t
    have hsets : (fun u => X u w) '' Icc 0 t =
        Set.range (fun u : Icc (0 : NNReal) t => X u.1 w) := by
      ext y
      simp
    rw [hsets]
    exact hBound
  have hContact (n : Nat) : P {w | R n w ≠ ⊤ ∧
      X ((R n w).untopD 0) w ≠ runningMaximum X ((R n w).untopD 0) w} = 0 := by
    have hGood : ∀ᵐ w ∂P, ¬ (R n w ≠ ⊤ ∧
        X ((R n w).untopD 0) w ≠ runningMaximum X ((R n w).untopD 0) w) := by
      filter_upwards [hClockPath, hXpath, hXbounded, hRvalue n] with w hclock hx hb hr
      rintro ⟨hfin, hnotContact⟩
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hInv : excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w = (u : WithTop NNReal) := by
        calc
          excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w = R n w := hr.symm
          _ = (u : WithTop NNReal) := hu.symm
      have hLevel := Bridges.canonicalExcursionInverseClockValueContinuousV2
        L w hclock.2.1 hclock.1 hclock.2.2.1 (s + 1 / ((n : NNReal) + 1))
      have hUntop : (excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w).untopD 0 = u := by
        rw [hInv]
        rfl
      have hRto : R n w = (u : WithTop NNReal) := hu.symm
      have hRuntop : (R n w).untopD 0 = u := by
        rw [hRto]
        rfl
      have hLu : L u w = s + 1 / ((n : NNReal) + 1) := by
        rw [← hUntop]
        apply hLevel
        rw [hInv]
        exact WithTop.coe_ne_top
      have hContactAt := WorkerC.continuousInverseContact X L w
        (fun t => (hx t).1) (hb) hclock.2.1 hclock.2.2.2
        (s + 1 / ((n : NNReal) + 1)) u hInv hLu
      have hnotContact' : X u w ≠ runningMaximum X u w := by
        simpa [hRuntop] using hnotContact
      exact hnotContact' hContactAt
    have hEq : {w | R n w ≠ ⊤ ∧
        X ((R n w).untopD 0) w ≠ runningMaximum X ((R n w).untopD 0) w} =ᵐ[P] (∅ : Set Omega) := by
      filter_upwards [hGood] with w hw
      apply propext
      constructor
      · intro he
        exact (hw he).elim
      · intro hf
        exact False.elim hf
    rw [measure_congr hEq]
    simp
  let D (n : Nat) : Set Omega := {w | w ∈ H ∧ R n w ≠ ⊤}
  let A : Set Omega := {w | w ∈ H ∧ T w ≠ ⊤}
  have hHlevel (t : NNReal) :
      MeasurableSet[F t] (H ∩ {w | T w ≤ (t : WithTop NNReal)}) :=
    (WorkerC.stoppedInformationCharacterisation F T hT H).1 hH t
  have hDstop (n : Nat) : MeasurableSet[InformationAtStop F (R n)] (D n) := by
    apply (WorkerC.stoppedInformationCharacterisation F (R n) (hR n) (D n)).2
    intro t
    have hOrder : ∀ᵐ w ∂P, T w ≤ R n w := by
      filter_upwards [hLe] with w hw
      exact hw n
    have hBad : P {w | ¬ T w ≤ R n w} = 0 := (ae_iff.mp hOrder)
    let U : Set Omega := H ∩ {w | R n w ≤ (t : WithTop NNReal)}
    let V : Set Omega := (H ∩ {w | T w ≤ (t : WithTop NNReal)}) ∩
      {w | R n w ≤ (t : WithTop NNReal)}
    let N : Set Omega := U ∩ {w | ¬ T w ≤ R n w}
    have hNzero : P N = 0 := by
      apply measure_mono_null (by intro w hw; exact hw.2)
      exact hBad
    have hNmeas : MeasurableSet[F t] N := hComplete t N hNzero
    have hVmeas : MeasurableSet[F t] V := (hHlevel t).inter (hR n t)
    have hUeq : U = V ∪ N := by
      ext w
      simp only [U, V, N, Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨hh, hRt⟩
        by_cases hTR : T w ≤ R n w
        · left
          exact ⟨⟨hh, le_trans hTR hRt⟩, hRt⟩
        · right
          exact ⟨⟨hh, hRt⟩, hTR⟩
      · rintro (⟨⟨hh, hTt⟩, hRt⟩ | ⟨⟨hh, hRt⟩, hTR⟩)
        · exact ⟨hh, hRt⟩
        · exact ⟨hh, hRt⟩
    have hUmeas : MeasurableSet[F t] U := by
      rw [hUeq]
      exact hVmeas.union hNmeas
    have hset : D n ∩ {w | R n w ≤ t} = U := by
      ext w
      constructor
      · rintro ⟨⟨hh, hfin⟩, hle⟩
        exact ⟨hh, hle⟩
      · rintro ⟨hh, hle⟩
        refine ⟨⟨hh, ?_⟩, hle⟩
        exact ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top t))
    rw [hset]
    exact hUmeas
  have hD (n : Nat) : MeasurableSet (D n) := by
    have hDlevel (k : Nat) : MeasurableSet (D n ∩ {w | R n w ≤ (k : NNReal)}) := by
      apply hFil.2 (k : NNReal)
      exact (WorkerC.stoppedInformationCharacterisation F (R n) (hR n) (D n)).1
        (hDstop n) (k : NNReal)
    have hUnion : D n = ⋃ k : Nat, D n ∩ {w | R n w ≤ (k : NNReal)} := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨hh, hfin⟩
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
        obtain ⟨k, hk⟩ := exists_nat_gt r
        refine ⟨k, ⟨hh, hfin⟩, ?_⟩
        change R n w ≤ (k : WithTop NNReal)
        rw [← hr]
        exact_mod_cast le_of_lt hk
      · rintro ⟨k, ⟨hh, hfin⟩, hle⟩
        exact ⟨hh, hfin⟩
    rw [hUnion]
    exact MeasurableSet.iUnion hDlevel
  have hDfin (n : Nat) (w : Omega) (hw : w ∈ D n) : R n w ≠ ⊤ := hw.2
  have hA : MeasurableSet A := by
    have hAlevel (k : Nat) : MeasurableSet (H ∩ {w | T w ≤ (k : NNReal)}) :=
      hFil.2 (k : NNReal) _ (hHlevel (k : NNReal))
    have hUnion : A = ⋃ k : Nat, H ∩ {w | T w ≤ (k : NNReal)} := by
      ext w
      simp only [A, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨hh, hfin⟩
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
        obtain ⟨k, hk⟩ := exists_nat_gt r
        refine ⟨k, hh, ?_⟩
        change T w ≤ (k : WithTop NNReal)
        rw [← hr]
        exact_mod_cast le_of_lt hk
      · rintro ⟨k, hh, hle⟩
        exact ⟨hh, ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top (k : NNReal)))⟩
    rw [hUnion]
    exact MeasurableSet.iUnion hAlevel
  obtain ⟨Y, V, Z, hY, hV, hZ, hYE0, hVE0, hZE, hEvents0, hLimit0⟩ :=
    WorkerC3.shiftedTripleConvergenceAlongContactStops
      P F hFil X L hX hContinuousLocal T R hT hR hTmeas hRmeas hLe hLim
  have hYE (n : Nat) : ∀ᵐ w ∂P, w ∈ D n →
      Y n w = ShiftedLocalTimeTriple X L (R n) w := by
    filter_upwards [hYE0 n] with w hw
    intro hDmem
    exact hw hDmem.2
  have hVE : ∀ᵐ w ∂P, w ∈ A → V w = ShiftedLocalTimeTriple X L T w := by
    filter_upwards [hVE0] with w hw
    intro hAmem
    exact hw hAmem.2
  have hEvents : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ D n ↔ w ∈ A := by
    filter_upwards [hEvents0] with w hw
    filter_upwards [hw] with n hn
    constructor
    · rintro ⟨hh, hr⟩
      exact ⟨hh, hn.mp hr⟩
    · rintro ⟨hh, ht⟩
      exact ⟨hh, hn.mpr ht⟩
  have hLimit : ∀ᵐ w ∂P, w ∈ A → ∀ u,
      Tendsto (fun n => Y n w u) atTop (nhds (V w u)) := by
    filter_upwards [hLimit0] with w hw hAmem
    exact hw hAmem.2
  have hPathLaw := WorkerC.localTimeRegenerationFromContactApproximation
    P F X L hReg R hR hContact D A hD hDstop hDfin hA T Y V Z
    hY hV hZ hYE hVE hZE hEvents hLimit
  intro C hC
  simpa only [A, T, Set.mem_setOf_eq, and_assoc] using hPathLaw C hC
