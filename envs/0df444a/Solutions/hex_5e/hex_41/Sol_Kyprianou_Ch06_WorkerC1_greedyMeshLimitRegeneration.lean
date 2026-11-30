-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyMeshLimitRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:17:42.157233+00:00
-- url     : https://prove2.me/submissions/7a88763b-30cb-4494-8340-e789fc66fb73

import Theorems.hex_96.hex_90.Thm_Kyprianou_Ch06_WorkerC1_rawTripleRegeneration
import Theorems.hex_1c.hex_13.Thm_Kyprianou_Ch06_WorkerC1_fixedRawGreedyMeshFormula
import Theorems.hex_de.hex_ed.Thm_Kyprianou_Ch06_WorkerC1_rawClockFromMeshEpochLimits
import Theorems.hex_79.hex_f3.Thm_Kyprianou_Ch06_WorkerC1_rawDrawdownOnCadlagPaths
import Theorems.hex_30.hex_da.Thm_Kyprianou_Ch06_WorkerC1_normalisedFiniteStopLevyLaw
import Theorems.hex_a3.hex_88.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshTranslatedCountLimit
import Theorems.hex_02.hex_41.Thm_Kyprianou_Ch06_WorkerC1_maximumRestartAtContact
import Theorems.hex_55.hex_2b.Thm_Kyprianou_Ch06_WorkerC1_delayedEpochPrefixCount
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d c : Nat → NNReal)
    (T : Nat → Nat → Omega → WithTop NNReal)
    (L : NNReal → Omega → NNReal)
    (hd : ∀ n, 0 < d n)
    (hc : Tendsto c atTop (nhds 0))
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hConv : ∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
      ∃ N : Nat, ∀ n ≥ N, ∀ t : NNReal, t ≤ b →
        dist (c n * ({i : Nat | T n i w ≤ (t : WithTop NNReal)}.ncard : NNReal))
          (L t w) < e)
    (hPaths : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ Monotone (fun t => L t w) ∧ L 0 w = 0) :
    LocalTimeRegeneration P F X L := by
  classical
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let D0 := insert 0 D
  have hD0c : D0.Countable := hDc.insert 0
  have hD0d : Dense D0 := hDd.mono (Set.subset_insert _ _)
  have hD00 : (0 : NNReal) ∈ D0 := Set.mem_insert _ _
  let g (t : NNReal) (z : NNReal → Real) := max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
  let A (q : ℚ≥0) (z : NNReal → Real) : WithTop NNReal :=
    ⨆ n : Nat, ⨅ r : ℚ≥0,
      if (q : NNReal) ≤ (r : NNReal) ∧ -(1 / ((n : Real)+1)) < z (r : NNReal) - g (r : NNReal) z
      then ((r : NNReal) : WithTop NNReal) else ⊤
  let H (n : Nat) : Nat → (NNReal → Real) → WithTop NNReal :=
    Nat.rec (fun _ => 0) (fun _ prev z => ⨅ q : ℚ≥0,
      if prev z + (d n : WithTop NNReal) < ((q : NNReal) : WithTop NNReal) then A q z else ⊤)
  let E (C : Set NNReal) (n : Nat) : Nat → WithTop NNReal :=
    Nat.rec 0 (fun _ prev => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | prev + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C}))
  have hRaw := WorkerC1.fixedRawGreedyMeshFormula P X hX D0 hD0c hD0d hD00 d
  have hHm : ∀ n i, Measurable (H n i) := hRaw.1
  have hE (C : Set NNReal) (n i : Nat) :
      E C n i + (d n : WithTop NNReal) ≤ E C n (i+1) := by
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact hr.1.le
  have hET (w : Omega) (n i : Nat) : E (MaximumContactTimes X w) n i = T n i w := by
    induction i with
    | zero => exact (hT0 n w).symm
    | succ i ih =>
      rw [hRec n i w]
      change sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | E (MaximumContactTimes X w) n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w}) = _
      rw [ih]
  have hRawT : ∀ᵐ w ∂P, ∀ n i, H n i (fun t => X t w) = T n i w := by
    filter_upwards [hRaw.2] with w hw
    intro n i
    exact (show H n i (fun t => X t w) = E (MaximumContactTimes X w) n i from hw n i).trans (hET w n i)
  obtain ⟨K,hKm,hK⟩ := WorkerC1.rawClockFromMeshEpochLimits H hHm c
  obtain ⟨R,hRm,hR⟩ := WorkerC1.rawDrawdownOnCadlagPaths
  let G (z : NNReal → Real) (t : NNReal) := (z t,R z t,K z t)
  have hG : Measurable G := measurable_pi_lambda _ fun t =>
    (measurable_pi_apply t).prodMk ((hRm t).prodMk (hKm t))
  have hlim : ∀ᵐ w ∂P, ∀ t : NNReal, Tendsto
      (fun n => c n * ({i : Nat | T n i w ≤ (t : WithTop NNReal)}.ncard : NNReal))
        atTop (nhds (L t w)) := by
    filter_upwards [hConv] with w hw
    intro t
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨N,hN⟩ := hw t e he
    exact ⟨N,fun n hn => hN n hn t le_rfl⟩
  have hStep (w : Omega) (n i : Nat) : T n i w + (d n : WithTop NNReal) ≤ T n (i+1) w := by
    rw [hRec]
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact hr.1.le
  apply WorkerC1.rawTripleRegeneration P F X hX hF hComplete hAdapted hIndependentOfPast L G hG
  · filter_upwards [hRawT,hlim,hPaths,hX.2.2.2.2] with w hT hL hp hx
    funext t
    have hClock : K (fun u => X u w) t = L t w := by
      apply hK _ t (fun n => {i : Nat | T n i w ≤ (t : WithTop NNReal)}.ncard) _ _ (hL t)
      intro n i
      rw [hT]
      exact WorkerC1.delayedEpochPrefixCount (fun j => T n j w) (d n) (hd n) (hStep w n) t i
    have hD : R (fun u => X u w) t = drawdown X t w := hR _ (fun u => (hx u).1)
      (fun u => by rcases (hx u).2 with h | h
                   · subst u; exact ⟨X 0 w,by simp⟩
                   · exact h) t
    simp [OriginalLocalTimeTriple,G,hClock,hD,hp.2.2]
  · intro tau hTau hContact
    let S : Set Omega := {w | tau w ≠ ⊤}
    by_cases hS : P S = 0
    · have he : ∀ᵐ w ∂P, tau w = ⊤ := by
        apply ae_iff.mpr
        exact hS
      filter_upwards [he] with w hw hf
      exact (hf hw).elim
    let Q : Measure Omega := (P S)⁻¹ • P.restrict S
    let r (w : Omega) := (tau w).untopD 0
    let Y : NNReal → Omega → Real := fun t w => X (r w+t) w-X (r w) w
    obtain ⟨hQ,hY,hSm⟩ := WorkerC1.normalisedFiniteStopLevyLaw P F X hX hF hComplete hAdapted
      hIndependentOfPast tau hTau hS
    letI : IsProbabilityMeasure Q := hQ
    have hRawYQ : ∀ᵐ w ∂Q, ∀ n i, H n i (fun t => Y t w) = E (MaximumContactTimes Y w) n i :=
      (WorkerC1.fixedRawGreedyMeshFormula Q Y hY D0 hD0c hD0d hD00 d).2
    have hRawY : ∀ᵐ w ∂P, tau w ≠ ⊤ → ∀ n i,
        H n i (fun t => Y t w) = E (MaximumContactTimes Y w) n i := by
      have hh : ∀ᵐ w ∂(P.restrict S), ∀ n i,
          H n i (fun t => Y t w) = E (MaximumContactTimes Y w) n i :=
        (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top P S))).mp hRawYQ
      exact (ae_restrict_iff' hSm).mp hh
    have hC : ∀ᵐ w ∂P, tau w ≠ ⊤ → X (r w) w = runningMaximum X (r w) w := by
      apply ae_iff.mpr
      simpa only [_root_.not_imp,not_not] using hContact
    filter_upwards [hRawY,hC,hlim,hX.2.2.2.2] with w hRaww hCw hL hx
    intro hf
    have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
      obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hx u).1) (fun u => by
          rcases (hx u).2 with h | h
          · subst u; exact ⟨X 0 w,by simp⟩
          · exact h) t
      exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    have hRestart := WorkerC1.maximumRestartAtContact X w (r w) (hCw hf) hb
    have hD : ∀ t : NNReal, t ∈ MaximumContactTimes Y w ↔ r w+t ∈ MaximumContactTimes X w :=
      fun t => (hRestart t).2
    have hyLim := WorkerC1.greedyMeshTranslatedCountLimit (MaximumContactTimes X w)
      (MaximumContactTimes Y w) (r w) hD d c hd hc (fun n i => T n i w)
      (E (MaximumContactTimes Y w)) (fun n => hT0 n w) (fun _ => rfl)
      (fun n i => hRec n i w) (fun _ _ => rfl) (fun t => L t w) hL
    have hYpath := Bridges.shiftedStoppedCadlagV2 (fun t => X t w) (r w) (X (r w) w) 0 ⊤
      (fun t => (hx t).1) (fun t ht => (hx t).2.resolve_left (ne_of_gt ht))
    simp only [ne_eq,not_true_eq_false,false_and,if_false] at hYpath
    funext t
    have hClock : K (fun u => Y u w) t = L (r w+t) w-L (r w) w := by
      apply hK _ t (fun n => {i : Nat | E (MaximumContactTimes Y w) n i ≤ (t : WithTop NNReal)}.ncard) _ _ (hyLim t)
      intro n i
      rw [hRaww hf]
      exact WorkerC1.delayedEpochPrefixCount (E (MaximumContactTimes Y w) n) (d n) (hd n)
        (hE (MaximumContactTimes Y w) n) t i
    have hDraw : R (fun u => Y u w) t = drawdown X (r w+t) w := by
      have he := hR (fun u => Y u w) hYpath.1 (fun u => by
        by_cases hu : u = 0
        · subst u; exact ⟨Y 0 w,by simp⟩
        · exact hYpath.2 u (pos_iff_ne_zero.mpr hu)) t
      change R (fun u => Y u w) t = runningMaximum Y t w-Y t w at he
      have hm : runningMaximum Y t w = runningMaximum X (r w+t) w-X (r w) w :=
        (hRestart t).1
      rw [he,hm]
      simp only [Y,drawdown]
      ring
    simp only [ShiftedLocalTimeTriple, hf, if_false, G]
    change (Y t w,drawdown X (r w+t) w,L (r w+t) w-L (r w) w) =
      (Y t w,R (fun u => Y u w) t,K (fun u => Y u w) t)
    rw [hClock,hDraw]
