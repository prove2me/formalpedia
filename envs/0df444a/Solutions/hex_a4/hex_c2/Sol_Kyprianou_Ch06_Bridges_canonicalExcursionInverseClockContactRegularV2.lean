-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockContactRegularV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T20:36:41.913196+00:00
-- url     : https://prove2.me/submissions/fe407910-e79c-45ad-a134-926d0fb4b5cc

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_60.hex_4a.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockValueContinuousV2
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hReg : IsRegularFor P X 0 (Set.Ici (0 : Real)))
    (s : NNReal) :
    P {w | excursionInverseClockV2 L s w ≠ ⊤ ∧ X ((excursionInverseClockV2 L s w).untopD 0) w ≠ runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w} = 0 := by
  have hBdd : ∀ (Y : NNReal → Real) (M : NNReal),
      (∀ t : NNReal, ContinuousWithinAt (fun u : NNReal => Y u) (Set.Ici t) t) →
      (∀ t : NNReal, t ≠ 0 → ∃ x : Real, Tendsto (fun u : NNReal => Y u) (nhdsWithin t (Set.Iio t)) (nhds x)) →
      BddAbove ((fun r => Y r) '' Set.Icc 0 M) := by
    intro Y M hRC hLeft
    by_contra hUnbdd
    rw [not_bddAbove_iff] at hUnbdd
    have hSeq : ∀ n : Nat, ∃ t : NNReal, t ∈ Set.Icc 0 M ∧ (n : Real) < Y t := by
      intro n
      obtain ⟨y, hyMem, hyGt⟩ := hUnbdd (n : Real)
      obtain ⟨t, htMem, rfl⟩ := hyMem
      exact ⟨t, htMem, hyGt⟩
    choose t htIcc htGt using hSeq
    have hCompact : IsCompact (Set.Icc (0 : NNReal) M) := isCompact_Icc
    obtain ⟨tstar, htstarMem, φ, hφmono, hφlim⟩ :=
      hCompact.tendsto_subseq (fun n => htIcc n)
    have hRight : ∃ U ∈ (nhds tstar), ∃ C : Real, ∀ u ∈ U ∩ Set.Ici tstar, Y u ≤ C := by
      have hTend : Tendsto (fun u : NNReal => Y u) (nhdsWithin tstar (Set.Ici tstar)) (nhds (Y tstar)) :=
        hRC tstar
      have hBall : Metric.ball (Y tstar) 1 ∈ nhds (Y tstar) := Metric.ball_mem_nhds _ (by norm_num)
      have hEvWithin : ∀ᶠ u in nhdsWithin tstar (Set.Ici tstar), Y u ∈ Metric.ball (Y tstar) 1 :=
        hTend.eventually hBall
      rw [eventually_nhdsWithin_iff] at hEvWithin
      rw [eventually_iff_exists_mem] at hEvWithin
      obtain ⟨U, hUmem, hU⟩ := hEvWithin
      refine ⟨U, hUmem, Y tstar + 1, fun u hu => ?_⟩
      have hImp : u ∈ Set.Ici tstar → Y u ∈ Metric.ball (Y tstar) 1 := hU u hu.1
      have huBall : Y u ∈ Metric.ball (Y tstar) 1 := hImp hu.2
      simp [Metric.ball, dist_eq_norm] at huBall
      have := abs_lt.mp huBall
      linarith
    obtain ⟨UR, hURmem, CR, hCR⟩ := hRight
    by_cases ht0 : tstar = 0
    · have hEvU : ∀ᶠ n in atTop, t (φ n) ∈ UR := hφlim.eventually hURmem
      have hEvLe : ∀ᶠ n in atTop, Y (t (φ n)) ≤ CR := by
        filter_upwards [hEvU] with n hn
        have hIci : t (φ n) ∈ Set.Ici tstar := by
          simp [Set.mem_Ici]
          rw [ht0]
          exact zero_le
        exact hCR _ ⟨hn, hIci⟩
      rw [eventually_atTop] at hEvLe
      obtain ⟨K, hK⟩ := hEvLe
      obtain ⟨N1, hN1⟩ := exists_nat_gt CR
      set N := max K N1 with hNdef
      have hNK : K ≤ N := le_max_left _ _
      have hN1N : N1 ≤ N := le_max_right _ _
      have hle : Y (t (φ N)) ≤ CR := hK N hNK
      have hgt1 : (N1 : Real) < Y (t (φ N)) := by
        have h1 : ((φ N : Nat) : Real) < Y (t (φ N)) := htGt (φ N)
        have h2 : (N1 : Real) ≤ ((φ N : Nat) : Real) := by
          have hle1 : N1 ≤ N := hN1N
          have hle2 : N ≤ φ N := hφmono.le_apply
          exact Nat.cast_le.mpr (le_trans hle1 hle2)
        linarith
      linarith
    · obtain ⟨xleft, hxleft⟩ := hLeft tstar ht0
      have hLeftB : ∃ U ∈ (nhds tstar), ∃ C : Real, ∀ u ∈ U ∩ Set.Iio tstar, Y u ≤ C := by
        have hBall : Metric.ball xleft 1 ∈ nhds xleft := Metric.ball_mem_nhds _ (by norm_num)
        have hEvWithin : ∀ᶠ u in nhdsWithin tstar (Set.Iio tstar), Y u ∈ Metric.ball xleft 1 :=
          hxleft.eventually hBall
        rw [eventually_nhdsWithin_iff] at hEvWithin
        rw [eventually_iff_exists_mem] at hEvWithin
        obtain ⟨U, hUmem, hU⟩ := hEvWithin
        refine ⟨U, hUmem, xleft + 1, fun u hu => ?_⟩
        have hImp : u ∈ Set.Iio tstar → Y u ∈ Metric.ball xleft 1 := hU u hu.1
        have huBall : Y u ∈ Metric.ball xleft 1 := hImp hu.2
        simp [Metric.ball, dist_eq_norm] at huBall
        have := abs_lt.mp huBall
        linarith
      obtain ⟨UL, hULmem, CL, hCL⟩ := hLeftB
      set U := UR ∩ UL with hUdef
      have hUmem : U ∈ nhds tstar := Filter.inter_mem hURmem hULmem
      set C := max CR CL with hCdef
      have hBoundU : ∀ u ∈ U, Y u ≤ C := by
        intro u hu
        have huR : u ∈ UR := hu.1
        have huL : u ∈ UL := hu.2
        rcases lt_or_ge u tstar with hlt | hge
        · have hIio : u ∈ Set.Iio tstar := hlt
          have hle : Y u ≤ CL := hCL _ ⟨huL, hIio⟩
          exact le_trans hle (le_max_right _ _)
        · have hIci : u ∈ Set.Ici tstar := hge
          have hle : Y u ≤ CR := hCR _ ⟨huR, hIci⟩
          exact le_trans hle (le_max_left _ _)
      have hEvU : ∀ᶠ n in atTop, t (φ n) ∈ U := hφlim.eventually hUmem
      have hEvLe : ∀ᶠ n in atTop, Y (t (φ n)) ≤ C := by
        filter_upwards [hEvU] with n hn
        exact hBoundU _ hn
      rw [eventually_atTop] at hEvLe
      obtain ⟨K, hK⟩ := hEvLe
      obtain ⟨N1, hN1⟩ := exists_nat_gt C
      set N := max K N1 with hNdef
      have hNK : K ≤ N := le_max_left _ _
      have hN1N : N1 ≤ N := le_max_right _ _
      have hle : Y (t (φ N)) ≤ C := hK N hNK
      have hgt1 : (N1 : Real) < Y (t (φ N)) := by
        have h1 : ((φ N : Nat) : Real) < Y (t (φ N)) := htGt (φ N)
        have h2 : (N1 : Real) ≤ ((φ N : Nat) : Real) := by
          have hle1 : N1 ≤ N := hN1N
          have hle2 : N ≤ φ N := hφmono.le_apply
          exact Nat.cast_le.mpr (le_trans hle1 hle2)
        linarith
      linarith
  have hLoc := hLocal
  obtain ⟨hFilt, hFRC, hMeasL, hAE, hNontriv, hRegen, hRegCase, hIrregCase⟩ := hLoc
  obtain ⟨hMeasX, hX0AE, hStat, hIndep, hCadAE⟩ := hX
  have hContAE : ∀ᵐ omega ∂P, Continuous (fun t : NNReal => L t omega) ∧ L 0 omega = 0 :=
      hRegCase hReg
  have hNull : ∀ᵐ omega ∂P, omega ∉ {w | excursionInverseClockV2 L s w ≠ ⊤ ∧ X ((excursionInverseClockV2 L s w).untopD 0) w ≠ runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w} := by
    filter_upwards [hAE, hCadAE, hContAE] with w hLgood hXcad hCont
    obtain ⟨hLrc, hLmono, hSupp⟩ := hLgood
    obtain ⟨hLcont, hL0⟩ := hCont
    intro hmem
    obtain ⟨hNe, hNContact⟩ := hmem
    have hInv : excursionInverseClockV2 L s w = inverseLocalTime L s w := rfl
    rw [hInv] at hNe hNContact
    have hLTs : L ((inverseLocalTime L s w).untopD 0) w = s :=
      Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockValueContinuousV2 L w hLmono hLcont hL0 s hNe
    obtain ⟨T0, hT0eq⟩ := WithTop.ne_top_iff_exists.mp hNe
    have hT0u : (inverseLocalTime L s w).untopD 0 = T0 := by
      have h1 : ((T0 : WithTop NNReal)).untopD 0 = T0 := WithTop.untopD_coe _ _
      rw [hT0eq] at h1
      exact h1
    have hu : inverseLocalTime L s w = (T0 : WithTop NNReal) := hT0eq.symm
    have hXrc : ∀ t, ContinuousWithinAt (fun r => X r w) (Set.Ici t) t := fun t => (hXcad t).1
    have hXleft : ∀ t : NNReal, t ≠ 0 → ∃ x : Real, Tendsto (fun u : NNReal => X u w) (nhdsWithin t (Set.Iio t)) (nhds x) := by
      intro t ht
      rcases (hXcad t).2 with h0 | hleft
      · exact absurd h0 ht
      · exact hleft
    have hb : ∀ t, BddAbove ((fun r => X r w) '' Set.Icc 0 t) :=
      fun t => hBdd _ t (fun u => (hXcad u).1) hXleft
    have hContact : X T0 w = runningMaximum X T0 w :=
      Kyprianou.Ch06.WorkerC.continuousInverseContact X L w hXrc hb hLmono hSupp s T0 hu (by rw [hT0u] at hLTs; exact hLTs)
    have hEq : ((inverseLocalTime L s w).untopD 0) = T0 := hT0u
    rw [hEq] at hNContact
    exact hNContact hContact
  exact (MeasureTheory.measure_eq_zero_iff_ae_notMem.mpr hNull)
