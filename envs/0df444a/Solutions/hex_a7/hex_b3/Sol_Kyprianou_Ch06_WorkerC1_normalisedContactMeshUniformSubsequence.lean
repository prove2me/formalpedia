-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.normalisedContactMeshUniformSubsequence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:47:48.043313+00:00
-- url     : https://prove2.me/submissions/2d3dd6ac-9bca-45d2-b1ce-5a0387ce62c3

import Mathlib
import Theorems.hex_49.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_residualGridTwoSidedTail
import Theorems.hex_8f.hex_bd.Thm_Kyprianou_Ch06_WorkerC1_uniformSubsequenceFromTailCauchy
import Theorems.hex_ab.hex_6d.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshPairPathwiseBounds
import Theorems.hex_10.hex_90.Thm_Kyprianou_Ch06_WorkerC1_locallyUniformLimitOfMeshCauchy
import Theorems.hex_72.hex_22.Thm_Kyprianou_Ch06_WorkerC1_uniformSecondMomentPreventsZeroLimit
import Theorems.hex_de.hex_79.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshDiscountGeometricBound
import Theorems.hex_42.hex_34.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshFiniteAtomicRepresentation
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
    (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hd : ∀ n, 0 < d n) (hc : ∀ n, 0 < c n)
    (hclim : Tendsto c atTop (nhds 0))
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal)
    (hEst :
    let D (n i : Nat) (w : Omega) : Real :=
      if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))
    let V (n : Nat) (w : Omega) : Real := (c n : Real) * ∑' i, D n i w
    let Z (n : Nat) (t : NNReal) (w : Omega) : Real :=
      (c n : Real) * ∑' i, if T n i w ≤ (t : WithTop NNReal) then D n i w else 0
    (∀ n, Integrable (V n) P ∧ Integrable (fun w => (V n w)^2) P ∧
      (∫ w, V n w ∂P) = 1 ∧ (∫ w, (V n w)^2 ∂P) ≤ 2) ∧
    (∀ n m, (∫ w, (V n w - V m w)^2 ∂P) ≤ 2 * ((c n : Real) + c m)) ∧
    (∀ n t, Measurable[F t] (Z n t) ∧ Integrable (Z n t) P ∧
      (∫ w, Z n t w ∂P) ≥ 1 - Real.exp (-(t : Real))) ∧
    (∀ n m t E, MeasurableSet[F t] E →
      |∫ w in E, Z n t w - Z m t w ∂P| ≤
        (∫ w in E, |V n w - V m w| ∂P) + ((c n : Real) + c m) * P.real E)) :
    ∃ (k : Nat → Nat) (L : NNReal → Omega → NNReal), StrictMono k ∧
      (∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
        ∃ N : Nat, ∀ n ≥ N, ∀ t : NNReal, t ≤ b →
          dist (c (k n) * ({i : Nat | T (k n) i w ≤ (t : WithTop NNReal)}.ncard : NNReal))
            (L t w) < e) ∧
      (∃ t : NNReal, 0 < P {w | L t w ≠ 0}) := by
  classical
  letI : P.IsComplete := ⟨fun E hE => hF.1.2 0 E (hComplete 0 E hE)⟩
  let D (n i : Nat) (w : Omega) : Real :=
    if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))
  let V (n : Nat) (w : Omega) : Real := (c n : Real) * ∑' i, D n i w
  let Z (n : Nat) (t : NNReal) (w : Omega) : Real :=
    (c n : Real) * ∑' i, if T n i w ≤ (t : WithTop NNReal) then D n i w else 0
  let A (n : Nat) (t : NNReal) (w : Omega) : NNReal :=
    c n * ({i : Nat | T n i w ≤ (t : WithTop NNReal)}.ncard : NNReal)
  have hstep (n : Nat) (w : Omega) (i : Nat) :
      T n i w + (d n : WithTop NNReal) ≤ T n (i+1) w := by
    rw [hRec n i w]
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact hr.1.le
  have hPair (n m : Nat) (w : Omega) :=
    Kyprianou.Ch06.WorkerC1.delayedMeshPairPathwiseBounds
      (fun i => T n i w) (fun i => T m i w) (d n) (d m) (hd n) (hd m)
      (hstep n w) (hstep m w) (c n) (c m)
  obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let S' := insert 0 S
  have hS'c : S'.Countable := hSc.insert 0
  have hS'd : Dense S' := hSd.mono (Set.subset_insert _ _)
  letI : Countable S' := hS'c.to_subtype
  letI : Nonempty S' := ⟨⟨0,Set.mem_insert _ _⟩⟩
  obtain ⟨sample,hsample⟩ := exists_surjective_nat S'
  have hsampleEq (n m : Nat) (e : Real) :
      {w | ∃ t : NNReal, e < dist (Z n t w) (Z m t w)} =
        {w | ∃ i : Nat, e < |Z n (sample i).val w-Z m (sample i).val w|} := by
    ext w
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨u,hu,heq⟩ := (hPair n m w).1 t
      obtain ⟨q,hq,hqt⟩ := hS'd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hu)
      obtain ⟨i,hi⟩ := hsample ⟨q,hq⟩
      refine ⟨i,?_⟩
      rw [hi]
      have hh := heq q ⟨hqt.1.le,hqt.2.le⟩
      change e < |Z n t w-Z m t w| at ht
      change e < |Z n q w-Z m q w|
      have hnq : Z n q w = Z n t w := hh.1
      have hmq : Z m q w = Z m t w := hh.2
      rw [hnq,hmq]
      exact ht
    · rintro ⟨i,hi⟩
      exact ⟨(sample i).val,by simpa [Real.dist_eq] using hi⟩
  have hVm (n : Nat) : Measurable (V n) :=
    (aemeasurable_iff_measurable (μ := P)).mp (hEst.1 n).1.aemeasurable
  have hVs (n m : Nat) : Integrable (fun w => (V n w - V m w)^2) P := by
    have hh := ((hEst.1 n).2.1.add (hEst.1 m).2.1).const_mul 2
    apply hh.mono' (((hVm n).sub (hVm m)).pow_const 2).aestronglyMeasurable
    filter_upwards with w
    change ‖(V n w-V m w)^2‖ ≤ 2*((V n w)^2+(V m w)^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (V n w+V m w)]
  have hTail : ∀ e p : Real, 0 < e → 0 < p → ∃ N : Nat, ∀ n m : Nat,
      N ≤ n → N ≤ m →
      P {w | ∃ t : NNReal, e < dist (Z n t w) (Z m t w)} ≤ ENNReal.ofReal p := by
    intro e p he hp
    let δ : Real := min (e/4) ((p*e)^2/64)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hcR : Tendsto (fun n => (c n : Real)) atTop (nhds 0) := by
      simpa [Function.comp_def] using NNReal.continuous_coe.continuousAt.tendsto.comp hclim
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hcR.eventually (gt_mem_nhds hδ))
    refine ⟨N,?_⟩
    intro n m hn hm
    let a : Real := (c n : Real)+(c m : Real)
    have ha : 0 ≤ a := by positivity
    have hsmall : a < e/2 := by
      have h1 := (hN n hn).trans_le (min_le_left (e/4) ((p*e)^2/64))
      have h2 := (hN m hm).trans_le (min_le_left (e/4) ((p*e)^2/64))
      dsimp [a]
      linarith
    have hsq : 2*a ≤ (p*e/4)^2 := by
      have h1 := (hN n hn).trans_le (min_le_right (e/4) ((p*e)^2/64))
      have h2 := (hN m hm).trans_le (min_le_right (e/4) ((p*e)^2/64))
      dsimp [a]
      nlinarith
    have hab : a < e := by linarith
    have hh := Kyprianou.Ch06.WorkerC1.residualGridTwoSidedTail P F hF.1.1 hF.1.2
      (fun t w => Z n t w-Z m t w) (fun w => V n w-V m w)
      (fun t => ((hEst.2.2.1 n t).1).sub ((hEst.2.2.1 m t).1))
      (fun t => ((hEst.2.2.1 n t).2.1).sub ((hEst.2.2.1 m t).2.1))
      ((hVm n).sub (hVm m)) ((hEst.1 n).1.sub (hEst.1 m).1) (hVs n m)
      a e (2*a) ha hab (hEst.2.1 n m) (hEst.2.2.2 n m) (fun i => (sample i).val)
    rw [hsampleEq]
    apply hh.trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
    have hs := Real.sqrt_le_sqrt hsq
    have hs' : Real.sqrt (2*a) ≤ p*e/4 := by
      simpa [Real.sqrt_sq (show 0 ≤ p*e/4 by positivity)] using hs
    nlinarith [mul_nonneg hp.le (show 0 ≤ e/2-a by linarith)]
  obtain ⟨k,W,hk,hW⟩ := Kyprianou.Ch06.WorkerC1.uniformSubsequenceFromTailCauchy P Z hTail
  have hC : ∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
      ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → ∀ t : NNReal, t ≤ b →
        dist (A (k n) t w) (A (k m) t w) < e := by
    filter_upwards [hW] with w hw
    intro b e he
    let ε := e/(8*Real.exp (b : Real))
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨N,hN⟩ := hw ε hε
    refine ⟨N,?_⟩
    intro n m hn hm t ht
    have hdiff (s : NNReal) (_hs : s ≤ b) : |Z (k n) s w-Z (k m) s w| ≤ 2*ε := by
      rw [← Real.dist_eq]
      have h1 := hN n hn s
      have h2 := hN m hm s
      have htri := dist_triangle (Z (k n) s w) (W s w) (Z (k m) s w)
      rw [dist_comm (W s w)] at htri
      linarith
    have hle := (hPair (k n) (k m) w).2 b (2*ε) (by positivity) hdiff t ht
    change dist (A (k n) t w) (A (k m) t w) ≤ _ at hle
    have hh : 2*Real.exp (b : Real)*(2*ε) = e/2 := by
      dsimp [ε]
      field_simp [Real.exp_ne_zero]
      <;> ring
    rw [hh] at hle
    linarith
  obtain ⟨L,hL⟩ := Kyprianou.Ch06.WorkerC1.locallyUniformLimitOfMeshCauchy P
    (fun n => A (k n)) hC
  refine ⟨k,L,hk,hL,?_⟩
  refine ⟨1,?_⟩
  by_contra! hzero
  have hzero' : ∀ᵐ w ∂P, L 1 w = 0 := by
    apply ae_iff.mpr
    exact le_antisymm hzero zero_le
  have hD (n : Nat) (w : Omega) := Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
    (fun i => T n i w) (d n) (hd n) (hstep n w)
  have hZv (n : Nat) (w : Omega) : 0 ≤ Z n 1 w ∧ Z n 1 w ≤ V n w := by
    exact ⟨mul_nonneg (c n).coe_nonneg ((hD n w).2.2 1).2.1,
      mul_le_mul_of_nonneg_left ((hD n w).2.2 1).2.2 (c n).coe_nonneg⟩
  have hZA (n : Nat) (w : Omega) : Z n 1 w ≤ (A n 1 w : Real) := by
    obtain ⟨U,hU,hU'⟩ := Kyprianou.Ch06.WorkerC1.delayedMeshFiniteAtomicRepresentation
      (fun i => T n i w) (d n) (hd n) (hstep n w) 1
    obtain ⟨hcard,hsum⟩ := hU' 1 le_rfl
    have hUf : U.filter (fun u => u ≤ (1:NNReal)) = U := Finset.filter_eq_self.mpr hU
    rw [hUf] at hcard hsum
    have hh : ∑ u ∈ U, Real.exp (-(u : Real)) ≤ (U.card : Real) := by
      calc
        _ ≤ ∑ _u ∈ U, (1:Real) := Finset.sum_le_sum
          (fun u _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr u.coe_nonneg))
        _ = _ := by simp
    have hs : Z n 1 w = (c n : Real) * ∑ u ∈ U, Real.exp (-(u : Real)) := congrArg (fun v : Real => (c n : Real)*v) hsum
    rw [hs]
    simp only [A,NNReal.coe_mul,NNReal.coe_natCast,← hcard]
    exact mul_le_mul_of_nonneg_left hh (c n).coe_nonneg
  have hZsq (n : Nat) : Integrable (fun w => (Z n 1 w)^2) P ∧
      (∫ w, (Z n 1 w)^2 ∂P) ≤ 2 := by
    have hp (w : Omega) : (Z n 1 w)^2 ≤ (V n w)^2 := by
      exact pow_le_pow_left₀ (hZv n w).1 (hZv n w).2 2
    have hi : Integrable (fun w => (Z n 1 w)^2) P := by
      apply (hEst.1 n).2.1.mono'
      · exact ((hEst.2.2.1 n 1).2.1.aemeasurable.pow_const 2).aestronglyMeasurable
      · exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hp w
    exact ⟨hi,(integral_mono hi (hEst.1 n).2.1 hp).trans (hEst.1 n).2.2.2⟩
  apply Kyprianou.Ch06.WorkerC1.uniformSecondMomentPreventsZeroLimit P
    (fun n w => Z (k n) 1 w) (1-Real.exp (-1))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
    (fun n => ⟨(hEst.2.2.1 (k n) 1).2.1,(hZsq (k n)).1⟩)
    (fun n w => (hZv (k n) w).1)
    (fun n => by have hh : 1 - Real.exp (-((1 : NNReal) : Real)) ≤ ∫ w, Z (k n) 1 w ∂P := (hEst.2.2.1 (k n) 1).2.2; simpa using hh)
    (fun n => (hZsq (k n)).2)
  filter_upwards [hL,hzero'] with w hw h0
  have hA : Tendsto (fun n => A (k n) 1 w) atTop (nhds 0) := by
    rw [← h0]
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨N,hN⟩ := hw 1 e he
    exact ⟨N,fun n hn => hN n hn 1 le_rfl⟩
  have hAR : Tendsto (fun n => (A (k n) 1 w : Real)) atTop (nhds 0) := by
    simpa [Function.comp_def] using NNReal.continuous_coe.continuousAt.tendsto.comp hA
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAR
    (fun n => (hZv (k n) w).1) (fun n => hZA (k n) w)
