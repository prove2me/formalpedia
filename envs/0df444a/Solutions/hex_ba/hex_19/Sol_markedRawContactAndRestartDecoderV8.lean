-- Prove2me | solution 1 for markedRawContactAndRestartDecoderV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:50:05.869912+00:00
-- url     : https://prove2.me/submissions/3aa5776b-467e-4157-a9b7-87ee808e676d

import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_20.hex_c5.Thm_Kyprianou_Ch06_WorkerC_indexedContactRawPathFunctional
import Theorems.hex_88.hex_ae.Thm_Kyprianou_Ch06_WorkerC_indexedContactHeightRawPathFunctional
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_27.hex_75.Thm_Kyprianou_Ch06_WorkerC_markedClockFullPathIndependence
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (F₀ : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F₀ X L)
    (hComplete₀ : ∀ t A, P A = 0 → @MeasurableSet Omega (F₀ t) A)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    ∃ (H : (NNReal → ℝ) → Nat → WithTop NNReal)
      (G : Nat → (NNReal → ℝ) → (NNReal → ℝ)), Measurable H ∧ (∀ n, Measurable (G n)) ∧
      (∀ᵐ w ∂P, ∀ n, H (fun t => X t w) n =
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})) ∧
      (∀ᵐ w ∂P, ∀ n t, G n (fun t => X t w) t =
        X ((H (fun t => X t w) n).untopD 0+t) w-X ((H (fun t => X t w) n).untopD 0) w) := by
  classical
  letI : P.IsComplete := Measure.isComplete_iff.mpr
    (fun A hA => hLocal.1.2 0 A (hComplete₀ 0 A hA))
  let d0 := TopologicalSpace.denseSeq NNReal
  let d (n : Nat) : NNReal := if d0 n = 0 then 1 else d0 n
  have hd0 : Dense (range d0) := TopologicalSpace.denseRange_denseSeq NNReal
  have hp : Dense (Ioi (0 : NNReal)) := by
    intro x
    rw [closure_Ioi]
    exact mem_Ici.mpr (show (0 : NNReal) ≤ x from zero_le)
  have hd : Dense (range d) := by
    apply dense_iff_inter_open.mpr
    intro U hU hne
    obtain ⟨x,⟨n,hn⟩,hx⟩ := hd0.exists_mem_open (hU.inter isOpen_Ioi)
      (hp.inter_open_nonempty U hU hne)
    refine ⟨x,hx.1,⟨n,?_⟩⟩
    simp [d,hn,ne_of_gt (show 0 < x from hx.2)]
  have hpos (n : Nat) : 0 < d n := by
    by_cases h : d0 n = 0
    · simp [d,h]
    · simp [d,h,pos_iff_ne_zero]

  obtain ⟨rate,hr,M,hM,hTail,hPrefix,hRect,hCount⟩ := hMarked
  obtain ⟨F,hNat,hRC,hF⟩ := Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation P X hX
  have hComplete (t : NNReal) (A : Set Omega) (hA : P A = 0) :
      @MeasurableSet Omega (F t) A := by
    obtain ⟨N,hAN,hNm,hN⟩ := exists_measurable_superset_of_null hA
    rw [hNat t]
    exact (le_sup_right : MeasurableSpace.generateFrom
      {B : Set Omega | ∃ N : Set Omega, MeasurableSet N ∧ P N = 0 ∧ B ⊆ N} ≤ _) A
      (MeasurableSpace.measurableSet_generateFrom
        ⟨N,hNm,hN,hAN⟩)
  have hAdapted (t : NNReal) : @Measurable Omega Real (F t) inferInstance (X t) := by
    have h := Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P
      (fun t w => if t = 0 then 0 else X t w) F hNat t
    by_cases ht : t = 0
    · subst t
      intro A hA
      by_cases hz : (0 : Real) ∈ A
      · have hn : P (X 0 ⁻¹' A)ᶜ = 0 := by
          rw [← measure_empty (μ := P)]
          apply measure_congr
          filter_upwards [hX.2.1] with w hw
          apply propext
          change (¬ X 0 w ∈ A) ↔ False
          simp [hw,hz]
        simpa only [compl_compl] using (hComplete 0 _ hn).compl
      · apply hComplete 0
        rw [← measure_empty (μ := P)]
        apply measure_congr
        filter_upwards [hX.2.1] with w hw
        apply propext
        change X 0 w ∈ A ↔ False
        simp [hw,hz]
    · simpa [ht] using h
  have hF' : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t) :=
    ⟨hF,fun t => by
      apply le_antisymm
      · exact le_iInf fun u => F.mono u.2.le
      · have hh := hRC.1 t
        rw [Filtration.rightCont_apply] at hh
        have hn : (nhdsWithin t (Ioi t)).NeBot := by infer_instance
        rw [if_pos hn] at hh
        apply le_trans _ hh
        exact le_iInf fun j => le_iInf fun hj => iInf_le (fun u : {u : NNReal // t < u} => F u.1) ⟨j,hj⟩⟩
  have hc : ∀ᵐ w ∂P, ∀ t, ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).Finite ∧
      L t w = ∑ i ∈ Finset.range (({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard+1), M i w := by
    filter_upwards [hCount] with w hw
    intro t
    obtain ⟨hf,he⟩ := hw t
    have hs : {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} =
        {r | X r w = runningMaximum X r w} ∩ Ioc 0 t := by
      ext u; simp [and_assoc,and_left_comm,and_comm]
    refine ⟨hs ▸ hf,?_⟩
    rw [he,← hs,Set.ncard_eq_toFinset_card _ hf]
  obtain ⟨H,hH,hEq⟩ := Kyprianou.Ch06.WorkerC.indexedContactRawPathFunctional P F X hX
    hNat hF' hComplete hAdapted d hd hpos
    (by filter_upwards [hc] with w hw; exact fun t => (hw t).1)
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let U (n : Nat) (x : NNReal → ℝ) : NNReal := (H x n).untopD 0
  let G (n : Nat) (x : NNReal → ℝ) (t : NNReal) :=
    E (x,U n x+t) - E (x,U n x)
  have hU (n : Nat) : Measurable (U n) :=
    (WithTop.measurable_untopD 0).comp ((measurable_pi_apply n).comp hH)
  have hG (n : Nat) : Measurable (G n) := by
    apply measurable_pi_lambda
    intro t
    exact (hE.comp (measurable_id.prodMk ((hU n).add_const t))).sub
      (hE.comp (measurable_id.prodMk (hU n)))
  refine ⟨H,G,hH,hG,hEq,?_⟩
  filter_upwards [hX.2.2.2.2] with w hw
  intro n t
  have hr : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t := fun t => (hw t).1
  simp only [G,hEval _ hr,U]

