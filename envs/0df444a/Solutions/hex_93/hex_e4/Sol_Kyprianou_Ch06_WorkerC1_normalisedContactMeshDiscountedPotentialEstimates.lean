-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.normalisedContactMeshDiscountedPotentialEstimates
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:21:41.406566+00:00
-- url     : https://prove2.me/submissions/6415feef-4794-4bc9-a1fa-c413025c5581

-- m16_93e_exact_66: repaired exact 93e (full-arg hC via 06 pattern) (full-arg hLow/hC + MemLp expand) (cross→expansion→full-arg, no thousands-line file; advisory only until pass). Fixes 63, no thousands-line file). Fixes 53 three linarith groups with full-arg truncated/comparison + genuine cross via 730cc18f/514c95de/08 lift.
-- Split discipline: no thousands-line file; single small exact file for durable submit.
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_29.hex_d4.Thm_Kyprianou_Ch06_WorkerC1_greedyEpochsAreMaximumContacts
import Theorems.hex_1a.hex_3e.Thm_Kyprianou_Ch06_WorkerC1_meshPotentialBaseProperties
import Theorems.hex_fb.hex_f5.Thm_Kyprianou_Ch06_WorkerC1_meshSecondMomentLeTwoMulDiag
import Theorems.hex_dc.hex_fb.Thm_Kyprianou_Ch06_WorkerC1_meshDiscountExpectationPow
import Theorems.hex_30.hex_fd.Thm_Kyprianou_Ch06_WorkerC1_renewalGeometricTsumMean
import Theorems.hex_fb.hex_16.Thm_Kyprianou_Ch06_WorkerC1_discountedMeshMeasurableIntegrable
import Theorems.hex_75.hex_3b.Thm_Kyprianou_Ch06_WorkerC1_truncatedMeanLowerBoundFromTail
import Theorems.hex_19.hex_6a.Thm_Kyprianou_Ch06_WorkerC1_meshComparisonFromCommonTail
import Theorems.hex_74.hex_62.Thm_Kyprianou_Ch06_WorkerC1_discountedMeshSecondMomentBound
import Theorems.hex_73.hex_0c.Thm_Kyprianou_Ch06_WorkerC1_meshCrossWeightedTailSandwich
import Theorems.hex_51.hex_4c.Thm_Kyprianou_Ch06_WorkerC1_orderedPairProductOfNonnegativeSeries
import Theorems.hex_48.hex_7b.Thm_Kyprianou_Ch06_WorkerC1_meshPointwiseVZBSplit
import Theorems.hex_de.hex_79.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshDiscountGeometricBound
import Theorems.hex_09.hex_13.Thm_Kyprianou_Ch06_WorkerC1_delayedContactInGivenFiltration
import Theorems.hex_5f.hex_65.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshWeightedTailBounds
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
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
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal) :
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
        (∫ w in E, |V n w - V m w| ∂P) + ((c n : Real) + c m) * P.real E) := by
  classical
  obtain ⟨H, hHm, hRawT, hRestart⟩ :=
    Kyprianou.Ch06.WorkerC1.commonRawGreedyMeshRestart P F X hX hF hComplete hAdapted
      hIndependentOfPast d T hT0 hRec
  have hatt : ∀ᵐ w ∂P, ∀ n i, T n i w ≠ ⊤ →
      (T n i w).untopD 0 ∈ MaximumContactTimes X w :=
    Kyprianou.Ch06.WorkerC1.greedyEpochsAreMaximumContacts P F X hX hF hComplete d T hT0 hRec
  have hPot := Kyprianou.Ch06.WorkerC1.meshPotentialBaseProperties P F X hX hF
    hComplete hAdapted hIndependentOfPast d c hd hc hclim T hT0 hRec hStop hNorm
  have hstep : ∀ k i w, T k i w + (d k : WithTop NNReal) ≤ T k (i + 1) w := by
    intro k i w; rw [hRec k i w]; apply le_sInf
    rintro _ ⟨r, ⟨hr_lt, _⟩, rfl⟩; exact le_of_lt hr_lt
  have hSecond := Kyprianou.Ch06.WorkerC1.meshSecondMomentLeTwoMulDiag P F X hX hF
    hComplete hAdapted hIndependentOfPast d c T hd hc hclim hT0 hRec hStop hNorm
  have hKle : ∀ k : Nat, ∑' i, ((c k : Real) *
      (∫ w, (((if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) ≤ 1 := by
    intro k
    have hDnn : ∀ i w, 0 ≤ (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) := by
      intro i w; split_ifs with h <;> [exact le_refl 0; exact Real.exp_nonneg _]
    have hDle : ∀ i w, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) ≤ 1 := by
      intro i w; split_ifs with h
      · exact zero_le_one
      · rw [Real.exp_le_one_iff]; apply neg_nonpos.mpr; positivity
    have hDmeas : ∀ i, Measurable (fun w : Omega =>
        (if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real)))) :=
      fun i => (Kyprianou.Ch06.WorkerC1.discountedMeshMeasurableIntegrable
        P F hF.1 (d k) (c k) (hd k) (T k) (hStop k)
        (fun i w => hstep k i w)).1 i
    have hDint : ∀ i, Integrable (fun w : Omega =>
        (if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real)))) P :=
      fun i => (integrable_const (1 : Real)).mono' (hDmeas i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hDnn i w)]; exact hDle i w)
    have hD2int : ∀ i, Integrable (fun w : Omega =>
        (((if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2)) P :=
      fun i => (integrable_const (1 : Real)).mono'
        ((hDmeas i).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1 := hDle i w; have h0 := hDnn i w; nlinarith)
    have hq_le : (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
        Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) ≤ 1 :=
      calc _ ≤ ∫ _ : Omega, (1 : Real) ∂P :=
            integral_mono (hDint 1) (integrable_const (1 : Real)) (fun w => hDle 1 w)
        _ = 1 := by simp
    have hq_lt : (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
        Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) < 1 := by
      have hcpos : (0 : Real) < (c k : Real) := by exact_mod_cast hc k
      have heq : (c k : Real) = 1 - (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) := by
        have h := congrArg (fun x : NNReal => (x : Real)) (hNorm k)
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr hq_le)] at h; exact h
      linarith
    have hq_nn : 0 ≤ (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
        Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) :=
      integral_nonneg fun w => hDnn 1 w
    have hexp : ∀ i, (∫ w, (if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) ∂P) =
        ((∫ w, (if T k 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) ^ i) :=
      fun i => Kyprianou.Ch06.WorkerC1.meshDiscountExpectationPow P F X hX hF
        hIndependentOfPast d T hT0 hRec hStop H hHm hRawT hRestart hatt hstep k i
    set q := (∫ w, (if T k 1 w = ⊤ then (0 : Real) else
      Real.exp (-(((T k 1 w).untopD 0 : NNReal) : Real))) ∂P) with hqdef
    have he_le : ∀ i, (∫ w, (((if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤ q ^ i := by
      intro i
      calc _ ≤ (∫ w, (if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) ∂P) :=
            integral_mono (hD2int i) (hDint i) (fun w => by
              have h0 := hDnn i w; have h1 := hDle i w; nlinarith)
        _ = q ^ i := by rw [hqdef]; exact hexp i
    have he_nn : ∀ i, 0 ≤ (∫ w, (((if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P) :=
      fun i => integral_nonneg fun w => by positivity
    have hsum_q : Summable (fun i => q ^ i) :=
      summable_geometric_of_lt_one hq_nn hq_lt
    have hsum_e : Summable (fun i => (∫ w, (((if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) :=
      Summable.of_nonneg_of_le he_nn he_le hsum_q
    have hgeom := Kyprianou.Ch06.WorkerC1.renewalGeometricTsumMean q hq_nn hq_lt
    have hfin : ∀ N, (∑ i ∈ Finset.range N, (c k : Real) *
        (∫ w, (((if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) ≤ 1 := by
      intro N
      have hle : (∑ i ∈ Finset.range N, (c k : Real) *
          (∫ w, (((if T k i w = ⊤ then (0 : Real) else
            Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) ≤
          (∑ i ∈ Finset.range N, (c k : Real) * q ^ i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (he_le i) (by exact_mod_cast (hc k).le)
      have hsum_le : (∑ i ∈ Finset.range N, (c k : Real) * q ^ i) ≤ 1 := by
        have h1 : (1 - q) * ∑' i, q ^ i = 1 := hgeom
        have h2 : (c k : Real) = 1 - q := by
          have h := congrArg (fun x : NNReal => (x : Real)) (hNorm k)
          rw [Real.coe_toNNReal _ (sub_nonneg.mpr hq_le)] at h
          rw [hqdef] at h ⊢; exact h
        have hmono : (∑ i ∈ Finset.range N, (c k : Real) * q ^ i) ≤
            (c k : Real) * ∑' i, q ^ i := by
          rw [←Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (hsum_q.sum_le_tsum _ (fun i _ => pow_nonneg hq_nn i))
            (by exact_mod_cast (hc k).le)
        have hval : (c k : Real) * ∑' i, q ^ i = 1 := by rw [h2]; exact h1
        linarith [hmono, hval]
      linarith [hle, hsum_le]
    exact le_of_tendsto (hsum_e.mul_left _).hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall hfin)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hBase := (hPot.1 n)
    have hUp := hSecond n
    have hKn1 := hKle n
    refine ⟨hBase.1, hBase.2.1, hBase.2.2, ?_⟩
    calc (∫ w, (((c n : Real) * ∑' i, (if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P)
        ≤ 2 * (∑' i, (c n : Real) * (∫ w, (((if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P)) := hUp
      _ ≤ 2 := by linarith [hKn1]
  · intro n m
    set Vn : Omega → Real := fun w => (c n : Real) * ∑' i,
      (if T n i w = ⊤ then (0 : Real) else
        Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) with hVn
    set Vm : Omega → Real := fun w => (c m : Real) * ∑' i,
      (if T m i w = ⊤ then (0 : Real) else
        Real.exp (-(((T m i w).untopD 0 : NNReal) : Real))) with hVm
    set Kn : Real := ∑' i, ((c n : Real) * (∫ w, (((if T n i w = ⊤ then (0 : Real) else
      Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P)) with hKn_def
    set Jm : Real := ∑' i, ((c m : Real) * (∫ w, (((if T m i w = ⊤ then (0 : Real) else
      Real.exp (-(((T m i w).untopD 0 : NNReal) : Real))))^2) ∂P)) with hJm_def
    set An : Real := (∫ w, (Vn w)^2 ∂P) with hAn_def
    set Bm : Real := (∫ w, (Vm w)^2 ∂P) with hBm_def
    set Cc : Real := (∫ w, Vn w * Vm w ∂P) with hCc_def
    have hA_le : An ≤ 2 * Kn := by
      have hD := hSecond n
      simpa [hVn, hAn_def, hKn_def] using hD
    have hB_le : Bm ≤ 2 * Jm := by
      have hD := hSecond m
      simpa [hVm, hBm_def, hJm_def] using hD
    have hKn_le : Kn ≤ 1 := by simpa [hKn_def] using (hKle n)
    have hJm_le : Jm ≤ 1 := by simpa [hJm_def] using (hKle m)
    have hcn_nn : (0 : Real) ≤ (c n : Real) := by positivity
    have hcm_nn : (0 : Real) ≤ (c m : Real) := by positivity
    have hVn_int : Integrable Vn P := (hPot.1 n).1
    have hVm_int : Integrable Vm P := (hPot.1 m).1
    have hVn2_int : Integrable (fun w => (Vn w)^2) P := (hPot.1 n).2.1
    have hVm2_int : Integrable (fun w => (Vm w)^2) P := (hPot.1 m).2.1
    have hMemVn : MemLp Vn 2 P :=
      (memLp_two_iff_integrable_sq hVn_int.aestronglyMeasurable).mpr hVn2_int
    have hMemVm : MemLp Vm 2 P :=
      (memLp_two_iff_integrable_sq hVm_int.aestronglyMeasurable).mpr hVm2_int
    have hCc_int : Integrable (fun w => Vn w * Vm w) P := by
      have hMul := MemLp.integrable_mul hMemVn hMemVm
      have heq : (Vn * Vm) = (fun w => Vn w * Vm w) := by funext w; rfl
      rw [heq] at hMul
      exact hMul
    have h2cc_int : Integrable (fun w => (2:Real) * (Vn w * Vm w)) P :=
      hCc_int.const_mul 2
    have hsum_int : Integrable (fun w => (Vn w)^2 + (Vm w)^2 - 2 * (Vn w * Vm w)) P :=
      (hVn2_int.add hVm2_int).sub h2cc_int
    have hExpand : (∫ w, (Vn w - Vm w)^2 ∂P) = An + Bm - 2 * Cc := by
      have hcongr : (∫ w, (Vn w - Vm w)^2 ∂P)
          = (∫ w, ((Vn w)^2 + (Vm w)^2 - 2 * (Vn w * Vm w)) ∂P) :=
        integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
      rw [hcongr]
      have hsub := integral_sub (hVn2_int.add hVm2_int) h2cc_int
      have hadd := integral_add hVn2_int hVm2_int
      have hmul : (∫ w, (2:Real) * (Vn w * Vm w) ∂P)
          = 2 * (∫ w, Vn w * Vm w ∂P) := integral_const_mul (2:Real) _
      simp only [Pi.add_apply] at hsub hadd hmul
      simp only [hAn_def, hBm_def, hCc_def]
      linarith [hsub, hadd, hmul]
    have hCross := Kyprianou.Ch06.WorkerC1.meshCrossWeightedTailSandwich
      P F X hX hF hComplete hAdapted hIndependentOfPast d c hd hc hclim
      T hT0 hRec hStop hNorm
    have hMeanAll : ∀ k, (∫ w, (c k : Real) * ∑' i,
        (if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) ∂P) = 1 :=
      fun k => (hPot.1 k).2.2
    have hStrict_all : ∀ a b (k : Nat),
        (1 - (c b : Real)) * (∫ w, ((if T a k w = ⊤ then (0 : Real) else
          Real.exp (-(((T a k w).untopD 0 : NNReal) : Real))))^2 ∂P) ≤
        (∫ w, (if T a k w = ⊤ then (0 : Real) else
          Real.exp (-(((T a k w).untopD 0 : NNReal) : Real))) *
          ((c b : Real) * ∑' j, if T a k w < T b j w then
            (if T b j w = ⊤ then (0 : Real) else
              Real.exp (-(((T b j w).untopD 0 : NNReal) : Real))) else 0) ∂P) ∧
        (∫ w, (if T a k w = ⊤ then (0 : Real) else
          Real.exp (-(((T a k w).untopD 0 : NNReal) : Real))) *
          ((c b : Real) * ∑' j, if T a k w < T b j w then
            (if T b j w = ⊤ then (0 : Real) else
              Real.exp (-(((T b j w).untopD 0 : NNReal) : Real))) else 0) ∂P) ≤
        ∫ w, ((if T a k w = ⊤ then (0 : Real) else
          Real.exp (-(((T a k w).untopD 0 : NNReal) : Real))))^2 ∂P := by
      intro a b k
      let f (s : WithTop NNReal) : Real :=
        if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))
      obtain ⟨hf,hfa,hfb,hf0,hftop,hfmul⟩ :=
        Kyprianou.Ch06.WorkerC1.extendedExponentialDiscountAlgebra
      let F' : Filtration NNReal (inferInstance : MeasurableSpace Omega) :=
        ⟨F,hF.1.1,hF.1.2⟩
      have hTau : IsStoppingTime F' (T a k) := hStop a k
      have hTauMeas : Measurable (T a k) :=
        hTau.measurable.mono hTau.measurableSpace_le le_rfl
      have hContact : ∀ᵐ w ∂P, (T a k w) ≠ ⊤ →
          ((T a k w).untopD 0) ∈ MaximumContactTimes X w :=
        hatt.mono fun w hw => hw a k
      have hTi : Measurable (T a k) := hTauMeas
      have hTj : ∀ j, Measurable (T b j) := fun j =>
        (show IsStoppingTime F' (T b j) from hStop b j).measurable.mono
          (show IsStoppingTime F' (T b j) from hStop b j).measurableSpace_le le_rfl
      let p (w : Omega) (s : WithTop NNReal) : Prop := T a k w < s
      have hp : ∀ w a' b', a' ≤ b' → p w a' → p w b' := fun w a' b' hab ha =>
        lt_of_lt_of_le ha hab
      have hpm : ∀ j, MeasurableSet {w | p w (T b j w)} := fun j =>
        measurableSet_lt hTi (hTj j)
      have hstep_b : ∀ j w, T b j w + (d b : WithTop NNReal) ≤ T b (j+1) w := fun j w => by
        rw [hRec]; apply le_sInf; rintro _ ⟨r,hr,rfl⟩; exact hr.1.le
      have hBracket : ∀ᵐ w ∂P,
          (∀ j, p w (T b j w) → T a k w ≤ T b j w) ∧
          (∀ j, ¬p w (T b j w) → T b j w ≤ T a k w) ∧
          (T a k w ≠ ⊤ → ∃ j, p w (T b j w)) := by
        filter_upwards with w
        refine ⟨?_, ?_, ?_⟩
        · intro j hj; exact hj.le
        · intro j hj; exact le_of_not_gt hj
        · intro hw
          obtain ⟨tt, htau⟩ := WithTop.ne_top_iff_exists.mp hw
          have htau' : T a k w = (tt : WithTop NNReal) := htau.symm
          have htime : ∀ (j : Nat), ((j : NNReal) * d b : WithTop NNReal) ≤ T b j w := by
            intro j; induction j with
            | zero => rw [hT0 b w]; simp only [Nat.cast_zero, WithTop.coe_zero, zero_mul]; exact le_rfl
            | succ j ih =>
                change (((j+1 : Nat) : NNReal) * d b : WithTop NNReal) ≤ T b (j+1) w
                rw [Nat.cast_succ]; change (((j : NNReal) + 1) * d b : WithTop NNReal) ≤ T b (j+1) w
                rw [add_mul, one_mul]
                calc ((j : NNReal) * d b : WithTop NNReal) + (d b : WithTop NNReal) ≤
                    T b j w + (d b : WithTop NNReal) := add_le_add_left ih _
                  _ ≤ T b (j+1) w := hstep_b j w
          obtain ⟨j,hj⟩ := exists_nat_gt (tt / d b)
          have ht : tt < (j : NNReal) * d b := (div_lt_iff₀ (hd b)).mp hj
          have hcast : (tt : WithTop NNReal) < ((j : NNReal) * d b : WithTop NNReal) := by
            exact_mod_cast ht
          have hlt : T a k w < T b j w := by
            rw [htau']; exact lt_of_lt_of_le hcast (htime j)
          exact ⟨j,hlt⟩
      have hE : ∀ s : NNReal, MeasurableSet[F s]
          (Set.univ ∩ {w | T a k w ≤ (s : WithTop NNReal)}) := fun s => by
        simpa only [Set.univ_inter] using hTau s
      have hTail := Kyprianou.Ch06.WorkerC1.greedyMeshWeightedTailBounds
        P F X hX hF hComplete hAdapted hIndependentOfPast d c
        T hd hc hclim hT0 hRec hStop hNorm H hHm hRawT hRestart hMeanAll b (T a k) hTau hContact
        Set.univ MeasurableSet.univ hE p hp hpm hBracket f hf hfb
      simp only [Measure.restrict_univ] at hTail
      have hRhs : (∫ w, f (T a k w) * f (T a k w) ∂P) =
          ∫ w, ((if T a k w = ⊤ then (0 : Real) else
            Real.exp (-(((T a k w).untopD 0 : NNReal) : Real))))^2 ∂P := by
        apply integral_congr_ae; filter_upwards with w; simp [f,pow_two]
      constructor
      · rw [← hRhs]; simpa [f,p] using hTail.1
      · rw [← hRhs]; simpa [f,p] using hTail.2
    have hC_ge : Kn + Jm - (c m : Real) * Kn - (c n : Real) * Jm ≤ Cc := by
      have hWeak_n := hCross n m
      have hStrict_m := hStrict_all m n
      -- per-epoch lower bounds
      have hDnn_n : ∀ i w, 0 ≤ (if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) := by
        intro i w; split_ifs with h <;> [exact le_refl 0; exact Real.exp_nonneg _]
      have hDnn_m : ∀ j w, 0 ≤ (if T m j w = ⊤ then (0 : Real) else
          Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) := by
        intro j w; split_ifs with h <;> [exact le_refl 0; exact Real.exp_nonneg _]
      have hDmeas_n : ∀ i, Measurable (fun w : Omega =>
          (if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) := fun i =>
        (Kyprianou.Ch06.WorkerC1.discountedMeshMeasurableIntegrable
          P F hF.1 (d n) (c n) (hd n) (T n) (hStop n)
          (fun i w => hstep n i w)).1 i
      have hDmeas_m : ∀ j, Measurable (fun w : Omega =>
          (if T m j w = ⊤ then (0 : Real) else
            Real.exp (-(((T m j w).untopD 0 : NNReal) : Real)))) := fun j =>
        (Kyprianou.Ch06.WorkerC1.discountedMeshMeasurableIntegrable
          P F hF.1 (d m) (c m) (hd m) (T m) (hStop m)
          (fun i w => hstep m i w)).1 j
      have hSumm_n : ∀ w, Summable (fun i => (if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) := by
        intro w
        exact (Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
          (fun i => T n i w) (d n) (hd n) (fun i => hstep n i w)).2.1
      have hSumm_m : ∀ w, Summable (fun j => (if T m j w = ⊤ then (0 : Real) else
          Real.exp (-(((T m j w).untopD 0 : NNReal) : Real)))) := by
        intro w
        exact (Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
          (fun i => T m i w) (d m) (hd m) (fun i => hstep m i w)).2.1
      -- summability of squared expectations via geometric majorant
      have hq_nn_n : 0 ≤ (∫ w, (if T n 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P) :=
        integral_nonneg fun w => hDnn_n 1 w
      have hq_nn_m : 0 ≤ (∫ w, (if T m 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T m 1 w).untopD 0 : NNReal) : Real))) ∂P) :=
        integral_nonneg fun w => hDnn_m 1 w
      have hexp_n : ∀ i, (∫ w, (if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) ∂P) =
          ((∫ w, (if T n 1 w = ⊤ then (0 : Real) else
            Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P) ^ i) :=
        fun i => Kyprianou.Ch06.WorkerC1.meshDiscountExpectationPow P F X hX hF
          hIndependentOfPast d T hT0 hRec hStop H hHm hRawT hRestart hatt hstep n i
      have hexp_m : ∀ i, (∫ w, (if T m i w = ⊤ then (0 : Real) else
          Real.exp (-(((T m i w).untopD 0 : NNReal) : Real))) ∂P) =
          ((∫ w, (if T m 1 w = ⊤ then (0 : Real) else
            Real.exp (-(((T m 1 w).untopD 0 : NNReal) : Real))) ∂P) ^ i) :=
        fun i => Kyprianou.Ch06.WorkerC1.meshDiscountExpectationPow P F X hX hF
          hIndependentOfPast d T hT0 hRec hStop H hHm hRawT hRestart hatt hstep m i
      have hDle_n : ∀ i w, (if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) ≤ 1 := by
        intro i w; split_ifs with h
        · exact zero_le_one
        · rw [Real.exp_le_one_iff]; apply neg_nonpos.mpr; positivity
      have hDle_m : ∀ j w, (if T m j w = ⊤ then (0 : Real) else
          Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) ≤ 1 := by
        intro j w; split_ifs with h
        · exact zero_le_one
        · rw [Real.exp_le_one_iff]; apply neg_nonpos.mpr; positivity
      have hD2int_n : ∀ i, Integrable (fun w : Omega =>
          (((if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2)) P := fun i =>
        (integrable_const (1 : Real)).mono' ((hDmeas_n i).pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h1 := hDle_n i w; have h0 := hDnn_n i w; nlinarith)
      have hD2int_m : ∀ j, Integrable (fun w : Omega =>
          (((if T m j w = ⊤ then (0 : Real) else
            Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))^2)) P := fun j =>
        (integrable_const (1 : Real)).mono' ((hDmeas_m j).pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h1 := hDle_m j w; have h0 := hDnn_m j w; nlinarith)
      have he_le_n : ∀ i, (∫ w, (((if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤
          ((∫ w, (if T n 1 w = ⊤ then (0 : Real) else
            Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P) ^ i) := by
        intro i
        calc _ ≤ (∫ w, (if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) ∂P) :=
              integral_mono (hD2int_n i)
                ((integrable_const (1 : Real)).mono' (hDmeas_n i).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun w => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hDnn_n i w)]; exact hDle_n i w))
                (fun w => by have h0 := hDnn_n i w; have h1 := hDle_n i w; nlinarith)
          _ = _ := hexp_n i
      have he_le_m : ∀ j, (∫ w, (((if T m j w = ⊤ then (0 : Real) else
          Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤
          ((∫ w, (if T m 1 w = ⊤ then (0 : Real) else
            Real.exp (-(((T m 1 w).untopD 0 : NNReal) : Real))) ∂P) ^ j) := by
        intro j
        calc _ ≤ (∫ w, (if T m j w = ⊤ then (0 : Real) else
            Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) ∂P) :=
              integral_mono (hD2int_m j)
                ((integrable_const (1 : Real)).mono' (hDmeas_m j).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun w => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hDnn_m j w)]; exact hDle_m j w))
                (fun w => by have h0 := hDnn_m j w; have h1 := hDle_m j w; nlinarith)
          _ = _ := hexp_m j
      have hq_lt_n : (∫ w, (if T n 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P) < 1 := by
        have hq_le : (∫ w, (if T n 1 w = ⊤ then (0 : Real) else
            Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P) ≤ 1 :=
          calc _ ≤ ∫ _ : Omega, (1 : Real) ∂P :=
                integral_mono ((integrable_const (1 : Real)).mono' (hDmeas_n 1).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun w => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hDnn_n 1 w)]; exact hDle_n 1 w))
                (integrable_const (1 : Real)) (fun w => hDle_n 1 w)
            _ = 1 := by simp
        have hcpos : (0 : Real) < (c n : Real) := by exact_mod_cast hc n
        have heq : (c n : Real) = 1 - (∫ w, (if T n 1 w = ⊤ then (0 : Real) else
            Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P) := by
          have h := congrArg (fun x : NNReal => (x : Real)) (hNorm n)
          rw [Real.coe_toNNReal _ (sub_nonneg.mpr hq_le)] at h; exact h
        linarith
      have hq_lt_m : (∫ w, (if T m 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T m 1 w).untopD 0 : NNReal) : Real))) ∂P) < 1 := by
        have hq_le : (∫ w, (if T m 1 w = ⊤ then (0 : Real) else
            Real.exp (-(((T m 1 w).untopD 0 : NNReal) : Real))) ∂P) ≤ 1 :=
          calc _ ≤ ∫ _ : Omega, (1 : Real) ∂P :=
                integral_mono ((integrable_const (1 : Real)).mono' (hDmeas_m 1).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun w => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hDnn_m 1 w)]; exact hDle_m 1 w))
                (integrable_const (1 : Real)) (fun w => hDle_m 1 w)
            _ = 1 := by simp
        have hcpos : (0 : Real) < (c m : Real) := by exact_mod_cast hc m
        have heq : (c m : Real) = 1 - (∫ w, (if T m 1 w = ⊤ then (0 : Real) else
            Real.exp (-(((T m 1 w).untopD 0 : NNReal) : Real))) ∂P) := by
          have h := congrArg (fun x : NNReal => (x : Real)) (hNorm m)
          rw [Real.coe_toNNReal _ (sub_nonneg.mpr hq_le)] at h; exact h
        linarith
      have hsum_q_n : Summable (fun i => ((∫ w, (if T n 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P) ^ i)) :=
        summable_geometric_of_lt_one hq_nn_n hq_lt_n
      have hsum_q_m : Summable (fun j => ((∫ w, (if T m 1 w = ⊤ then (0 : Real) else
          Real.exp (-(((T m 1 w).untopD 0 : NNReal) : Real))) ∂P) ^ j)) :=
        summable_geometric_of_lt_one hq_nn_m hq_lt_m
      have he_nn_n : ∀ i, 0 ≤ (∫ w, (((if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P) :=
        fun i => integral_nonneg fun w => by positivity
      have he_nn_m : ∀ j, 0 ≤ (∫ w, (((if T m j w = ⊤ then (0 : Real) else
          Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))^2) ∂P) :=
        fun j => integral_nonneg fun w => by positivity
      have hsa_n : Summable (fun i => (∫ w, (((if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P)) :=
        Summable.of_nonneg_of_le he_nn_n he_le_n hsum_q_n
      have hsa_m : Summable (fun j => (∫ w, (((if T m j w = ⊤ then (0 : Real) else
          Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))^2) ∂P)) :=
        Summable.of_nonneg_of_le he_nn_m he_le_m hsum_q_m
      -- cross integrands
      set Fn : Nat → Omega → Real := fun i w =>
        (if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) *
        ((c m : Real) * ∑' j, if T n i w ≤ T m j w then
          (if T m j w = ⊤ then (0 : Real) else
            Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) with hFn_def
      set Gm : Nat → Omega → Real := fun j w =>
        (if T m j w = ⊤ then (0 : Real) else
          Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) *
        ((c n : Real) * ∑' i, if T m j w < T n i w then
          (if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) with hGm_def
      have hTi_meas : ∀ i, Measurable (T n i) := by
        intro i
        let F'' : Filtration NNReal (inferInstance : MeasurableSpace Omega) :=
          ⟨F,hF.1.1,hF.1.2⟩
        exact (show IsStoppingTime F'' (T n i) from hStop n i).measurable.mono
          (show IsStoppingTime F'' (T n i) from hStop n i).measurableSpace_le le_rfl
      have hTj_meas : ∀ j, Measurable (T m j) := by
        intro j
        let F'' : Filtration NNReal (inferInstance : MeasurableSpace Omega) :=
          ⟨F,hF.1.1,hF.1.2⟩
        exact (show IsStoppingTime F'' (T m j) from hStop m j).measurable.mono
          (show IsStoppingTime F'' (T m j) from hStop m j).measurableSpace_le le_rfl
      have hFn_meas : ∀ i, Measurable (Fn i) := by
        intro i
        have hinner : Measurable (fun w : Omega => (∑' j, if T n i w ≤ T m j w then
            (if T m j w = ⊤ then (0 : Real) else
              Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0)) := by
          apply Measurable.tsum
          intro j
          exact Measurable.ite (measurableSet_le (hTi_meas i) (hTj_meas j)) (hDmeas_m j) measurable_const
        exact (hDmeas_n i).mul (measurable_const.mul hinner)
      have hGm_meas : ∀ j, Measurable (Gm j) := by
        intro j
        have hinner : Measurable (fun w : Omega => (∑' i, if T m j w < T n i w then
            (if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0)) := by
          apply Measurable.tsum
          intro i
          exact Measurable.ite (measurableSet_lt (hTj_meas j) (hTi_meas i)) (hDmeas_n i) measurable_const
        exact (hDmeas_m j).mul (measurable_const.mul hinner)
      have hFn_nn : ∀ i w, 0 ≤ Fn i w := by
        intro i w
        simp only [hFn_def]
        apply mul_nonneg (hDnn_n i w)
        apply mul_nonneg (by positivity)
        apply tsum_nonneg fun j => by
          by_cases hj : T n i w ≤ T m j w <;> simp [hj, hDnn_m j w]
      have hGm_nn : ∀ j w, 0 ≤ Gm j w := by
        intro j w
        simp only [hGm_def]
        apply mul_nonneg (hDnn_m j w)
        apply mul_nonneg (by positivity)
        apply tsum_nonneg fun i => by
          by_cases hi : T m j w < T n i w <;> simp [hi, hDnn_n i w]
      have hVm_nn_all : ∀ w, 0 ≤ Vm w := fun w => by
        simp only [hVm]
        apply mul_nonneg (by positivity)
        exact tsum_nonneg fun j => hDnn_m j w
      have hVn_nn_all : ∀ w, 0 ≤ Vn w := fun w => by
        simp only [hVn]
        apply mul_nonneg (by positivity)
        exact tsum_nonneg fun i => hDnn_n i w
      have hFn_int : ∀ i, Integrable (Fn i) P := by
        intro i
        have hle : ∀ᵐ w ∂P, ‖Fn i w‖ ≤ Vm w := by
          filter_upwards with w
          have hnn_if : ∀ j, 0 ≤ (if T n i w ≤ T m j w then
              (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) := fun j => by
            by_cases hj : T n i w ≤ T m j w <;> simp [hj, hDnn_m j w]
          have hle_if : ∀ j, (if T n i w ≤ T m j w then
              (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) ≤
              (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) := fun j => by
            by_cases hj : T n i w ≤ T m j w <;> simp [hj, hDnn_m j w]
          have hSumm_if : Summable (fun j => (if T n i w ≤ T m j w then
              (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0)) :=
            Summable.of_nonneg_of_le hnn_if hle_if (hSumm_m w)
          have hsub : (∑' j, if T n i w ≤ T m j w then
              (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) ≤
              ∑' j, (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) :=
            Summable.tsum_le_tsum hle_if hSumm_if (hSumm_m w)
          have hFn_eq : Fn i w = (if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) *
              ((c m : Real) * ∑' j, if T n i w ≤ T m j w then
                (if T m j w = ⊤ then (0 : Real) else
                  Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) := by
            simp only [hFn_def]
          have hVm_nn_w : 0 ≤ Vm w := hVm_nn_all w
          have hFn_nn_w : 0 ≤ Fn i w := hFn_nn i w
          rw [Real.norm_eq_abs, abs_of_nonneg hFn_nn_w]
          have h1 : (if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) ≤ 1 := hDle_n i w
          have h2 : ((c m : Real) * ∑' j, if T n i w ≤ T m j w then
              (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) ≤ Vm w := by
            simp only [hVm]; exact mul_le_mul_of_nonneg_left hsub (by positivity)
          calc Fn i w = (if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) *
              ((c m : Real) * ∑' j, if T n i w ≤ T m j w then
                (if T m j w = ⊤ then (0 : Real) else
                  Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) := hFn_eq
            _ ≤ 1 * Vm w := mul_le_mul h1 h2 (by positivity) zero_le_one
            _ = Vm w := one_mul _
        exact hVm_int.mono' (hFn_meas i).aestronglyMeasurable hle
      have hGm_int : ∀ j, Integrable (Gm j) P := by
        intro j
        have hle : ∀ᵐ w ∂P, ‖Gm j w‖ ≤ Vn w := by
          filter_upwards with w
          have hnn_if : ∀ i, 0 ≤ (if T m j w < T n i w then
              (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) := fun i => by
            by_cases hi : T m j w < T n i w <;> simp [hi, hDnn_n i w]
          have hle_if : ∀ i, (if T m j w < T n i w then
              (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) ≤
              (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) := fun i => by
            by_cases hi : T m j w < T n i w <;> simp [hi, hDnn_n i w]
          have hSumm_if : Summable (fun i => (if T m j w < T n i w then
              (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0)) :=
            Summable.of_nonneg_of_le hnn_if hle_if (hSumm_n w)
          have hsub : (∑' i, if T m j w < T n i w then
              (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) ≤
              ∑' i, (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) :=
            Summable.tsum_le_tsum hle_if hSumm_if (hSumm_n w)
          have hVn_nn_w : 0 ≤ Vn w := hVn_nn_all w
          have hGm_nn_w : 0 ≤ Gm j w := hGm_nn j w
          rw [Real.norm_eq_abs, abs_of_nonneg hGm_nn_w]
          have hGm_eq : Gm j w = (if T m j w = ⊤ then (0 : Real) else
              Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) *
              ((c n : Real) * ∑' i, if T m j w < T n i w then
                (if T n i w = ⊤ then (0 : Real) else
                  Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) := by
            simp only [hGm_def]
          have h1 : (if T m j w = ⊤ then (0 : Real) else
              Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) ≤ 1 := hDle_m j w
          have h2 : ((c n : Real) * ∑' i, if T m j w < T n i w then
              (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) ≤ Vn w := by
            simp only [hVn]; exact mul_le_mul_of_nonneg_left hsub (by positivity)
          calc Gm j w = (if T m j w = ⊤ then (0 : Real) else
              Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) *
              ((c n : Real) * ∑' i, if T m j w < T n i w then
                (if T n i w = ⊤ then (0 : Real) else
                  Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) := hGm_eq
            _ ≤ 1 * Vn w := mul_le_mul h1 h2 (by positivity) zero_le_one
            _ = Vn w := one_mul _
        exact hVn_int.mono' (hGm_meas j).aestronglyMeasurable hle
      have hFn_le : ∀ i, (∫ w, Fn i w ∂P) ≤
          (∫ w, (((if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P) := by
        intro i
        have h := (hWeak_n i).2
        simpa [hFn_def] using h
      have hGm_le : ∀ j, (∫ w, Gm j w ∂P) ≤
          (∫ w, (((if T m j w = ⊤ then (0 : Real) else
            Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))^2) ∂P) := by
        intro j
        have h := (hStrict_m j).2
        simpa [hGm_def] using h
      have hFn_nn_int : ∀ i, 0 ≤ (∫ w, Fn i w ∂P) :=
        fun i => integral_nonneg fun w => hFn_nn i w
      have hGm_nn_int : ∀ j, 0 ≤ (∫ w, Gm j w ∂P) :=
        fun j => integral_nonneg fun w => hGm_nn j w
      have hsb_n : Summable (fun i => (∫ w, Fn i w ∂P)) :=
        Summable.of_nonneg_of_le hFn_nn_int hFn_le hsa_n
      have hsb_m : Summable (fun j => (∫ w, Gm j w ∂P)) :=
        Summable.of_nonneg_of_le hGm_nn_int hGm_le hsa_m
      have hnorm_n : Summable (fun i => ∫ w, ‖Fn i w‖ ∂P) := by
        have heq : ∀ i, (∫ w, ‖Fn i w‖ ∂P) = (∫ w, Fn i w ∂P) := by
          intro i
          apply integral_congr_ae; filter_upwards with w
          rw [Real.norm_eq_abs, abs_of_nonneg (hFn_nn i w)]
        have hfun : (fun i => ∫ w, ‖Fn i w‖ ∂P) = (fun i => ∫ w, Fn i w ∂P) :=
          funext heq
        rw [hfun]; exact hsb_n
      have hnorm_m : Summable (fun j => ∫ w, ‖Gm j w‖ ∂P) := by
        have heq : ∀ j, (∫ w, ‖Gm j w‖ ∂P) = (∫ w, Gm j w ∂P) := by
          intro j
          apply integral_congr_ae; filter_upwards with w
          rw [Real.norm_eq_abs, abs_of_nonneg (hGm_nn j w)]
        have hfun : (fun j => ∫ w, ‖Gm j w‖ ∂P) = (fun j => ∫ w, Gm j w ∂P) :=
          funext heq
        rw [hfun]; exact hsb_m
      have hinter_n : (∑' i, (∫ w, Fn i w ∂P)) = (∫ w, (∑' i, Fn i w) ∂P) :=
        integral_tsum_of_summable_integral_norm (fun i => hFn_int i) hnorm_n
      have hinter_m : (∑' j, (∫ w, Gm j w ∂P)) = (∫ w, (∑' j, Gm j w) ∂P) :=
        integral_tsum_of_summable_integral_norm (fun j => hGm_int j) hnorm_m
      have hsum_weak : (1 - (c m : Real)) * (∑' i, (∫ w, (((if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P)) ≤
          ∑' i, (∫ w, Fn i w ∂P) := by
        have hpt : ∀ i, (1 - (c m : Real)) *
            (∫ w, (((if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤
            (∫ w, Fn i w ∂P) := fun i => (hWeak_n i).1
        have hsm : Summable (fun i => (1 - (c m : Real)) *
            (∫ w, (((if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P)) :=
          hsa_n.mul_left _
        have hle := Summable.tsum_le_tsum hpt hsm hsb_n
        rwa [hsa_n.tsum_mul_left] at hle
      have hsum_strict : (1 - (c n : Real)) * (∑' j, (∫ w, (((if T m j w = ⊤ then (0 : Real) else
          Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))^2) ∂P)) ≤
          ∑' j, (∫ w, Gm j w ∂P) := by
        have hpt : ∀ j, (1 - (c n : Real)) *
            (∫ w, (((if T m j w = ⊤ then (0 : Real) else
              Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤
            (∫ w, Gm j w ∂P) := fun j => (hStrict_m j).1
        have hsm : Summable (fun j => (1 - (c n : Real)) *
            (∫ w, (((if T m j w = ⊤ then (0 : Real) else
              Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))^2) ∂P)) :=
          hsa_m.mul_left _
        have hle := Summable.tsum_le_tsum hpt hsm hsb_m
        rwa [hsa_m.tsum_mul_left] at hle
      have hprod_eq : ∀ w,
          Vn w * Vm w = (c n : Real) * (∑' i, Fn i w) + (c m : Real) * (∑' j, Gm j w) := by
        intro w
        have ha : ∀ i, 0 ≤ (if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) := fun i => hDnn_n i w
        have hb : ∀ j, 0 ≤ (if T m j w = ⊤ then (0 : Real) else
            Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) := fun j => hDnn_m j w
        have hord := Kyprianou.Ch06.WorkerC1.orderedPairProductOfNonnegativeSeries
          (fun i => T n i w) (fun j => T m j w)
          (fun i => (if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))
          (fun j => (if T m j w = ⊤ then (0 : Real) else
            Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))
          ha hb (hSumm_n w) (hSumm_m w)
        have hU : (∑' i, Fn i w) = (c m : Real) *
            (∑' i, (if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) *
              ∑' j, if T n i w ≤ T m j w then
                (if T m j w = ⊤ then (0 : Real) else
                  Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) := by
          have h1 : (∑' i, Fn i w) =
              ∑' i, (c m : Real) * ((if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) *
                ∑' j, if T n i w ≤ T m j w then
                  (if T m j w = ⊤ then (0 : Real) else
                    Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) := by
            apply tsum_congr; intro i; simp only [hFn_def]; ring
          have h2 : (∑' i, (c m : Real) * ((if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) *
                ∑' j, if T n i w ≤ T m j w then
                  (if T m j w = ⊤ then (0 : Real) else
                    Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0)) =
              (c m : Real) *
              (∑' i, (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) *
                ∑' j, if T n i w ≤ T m j w then
                  (if T m j w = ⊤ then (0 : Real) else
                    Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) :=
            tsum_mul_left
          rw [h1, h2]
        have hV : (∑' j, Gm j w) = (c n : Real) *
            (∑' j, (if T m j w = ⊤ then (0 : Real) else
              Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) *
              ∑' i, if T m j w < T n i w then
                (if T n i w = ⊤ then (0 : Real) else
                  Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) := by
          have h1 : (∑' j, Gm j w) =
              ∑' j, (c n : Real) * ((if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) *
                ∑' i, if T m j w < T n i w then
                  (if T n i w = ⊤ then (0 : Real) else
                    Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) := by
            apply tsum_congr; intro j; simp only [hGm_def]; ring
          -- avoid parser ambiguity: state factored form explicitly
          have h2 : (∑' j, (c n : Real) * ((if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) *
                ∑' i, if T m j w < T n i w then
                  (if T n i w = ⊤ then (0 : Real) else
                    Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0)) =
              (c n : Real) *
              (∑' j, (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) *
                ∑' i, if T m j w < T n i w then
                  (if T n i w = ⊤ then (0 : Real) else
                    Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) :=
            tsum_mul_left
          rw [h1, h2]
        simp only [hVn, hVm] at ⊢
        have hVn_eq : (c n : Real) * ∑' i, (if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) =
            Vn w := by simp [hVn]
        have hVm_eq : (c m : Real) * ∑' j, (if T m j w = ⊤ then (0 : Real) else
            Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) =
            Vm w := by simp [hVm]
        calc Vn w * Vm w
            = ((c n : Real) * ∑' i, (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) *
              ((c m : Real) * ∑' j, (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real)))) := by
                simp [hVn, hVm]
          _ = (c n : Real) * (c m : Real) *
              ((∑' i, (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) *
              (∑' j, (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))) := by ring
          _ = (c n : Real) * (c m : Real) *
              ((∑' i, (if T n i w = ⊤ then (0 : Real) else
                Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) *
                ∑' j, if T n i w ≤ T m j w then _ else 0) +
              (∑' j, (if T m j w = ⊤ then (0 : Real) else
                Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) *
                ∑' i, if T m j w < T n i w then _ else 0)) := by rw [hord]
          _ = (c n : Real) * (∑' i, Fn i w) + (c m : Real) * (∑' j, Gm j w) := by
            rw [hU, hV]; ring
      have hCc_eq : Cc = (c n : Real) * (∫ w, (∑' i, Fn i w) ∂P) +
          (c m : Real) * (∫ w, (∑' j, Gm j w) ∂P) := by
        have hpoint : ∀ w, Vn w * Vm w =
            (c n : Real) * (∑' i, Fn i w) + (c m : Real) * (∑' j, Gm j w) :=
          hprod_eq
        have hIntF : Integrable (fun w => (∑' i, Fn i w)) P := by
          have hdom : ∀ᵐ w ∂P, ‖(∑' i, Fn i w)‖ ≤ (1 / (c n : Real)) * (Vn w * Vm w) := by
            filter_upwards with w
            rw [Real.norm_eq_abs]
            have hnnF : 0 ≤ (∑' i, Fn i w) := tsum_nonneg fun i => hFn_nn i w
            have hnnV : 0 ≤ Vn w * Vm w :=
              mul_nonneg (hVn_nn_all w) (hVm_nn_all w)
            have hcn_pos : (0 : Real) < (c n : Real) := by exact_mod_cast hc n
            rw [abs_of_nonneg hnnF]
            have hle : (∑' i, Fn i w) ≤ (1 / (c n : Real)) * (Vn w * Vm w) := by
              have hTail_le : ∀ i, ((c m : Real) * ∑' j, if T n i w ≤ T m j w then
                  (if T m j w = ⊤ then (0 : Real) else
                    Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) ≤ Vm w := by
                intro i
                have hle_tail : ∀ j, (if T n i w ≤ T m j w then
                    (if T m j w = ⊤ then (0 : Real) else
                      Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) ≤
                    (if T m j w = ⊤ then (0 : Real) else
                      Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) := by
                  intro j
                  by_cases hj : T n i w ≤ T m j w
                  · simp only [hj, if_true, le_refl]
                  · simp only [hj, if_false]
                    exact hDnn_m j w
                have hnn_tail : ∀ j, 0 ≤ (if T n i w ≤ T m j w then
                    (if T m j w = ⊤ then (0 : Real) else
                      Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) := by
                  intro j
                  by_cases hj : T n i w ≤ T m j w
                  · simp only [hj, if_true]
                    exact hDnn_m j w
                  · simp only [hj, if_false]
                    exact le_refl 0
                have hSumm_tail : Summable (fun j => (if T n i w ≤ T m j w then
                    (if T m j w = ⊤ then (0 : Real) else
                      Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0)) :=
                  Summable.of_nonneg_of_le hnn_tail hle_tail (hSumm_m w)
                have hle_sum : (∑' j, if T n i w ≤ T m j w then
                    (if T m j w = ⊤ then (0 : Real) else
                      Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0) ≤
                    ∑' j, (if T m j w = ⊤ then (0 : Real) else
                      Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) :=
                  Summable.tsum_le_tsum hle_tail hSumm_tail (hSumm_m w)
                calc ((c m : Real) * ∑' j, if T n i w ≤ T m j w then
                      (if T m j w = ⊤ then (0 : Real) else
                        Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) else 0)
                    ≤ (c m : Real) * ∑' j, (if T m j w = ⊤ then (0 : Real) else
                      Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) :=
                      mul_le_mul_of_nonneg_left hle_sum (by positivity)
                  _ = Vm w := by simp only [hVm]
              have hFn_le_Vm : ∀ i, Fn i w ≤
                  (if T n i w = ⊤ then (0 : Real) else
                    Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) * Vm w := by
                intro i
                simp only [hFn_def]
                exact mul_le_mul_of_nonneg_left (hTail_le i) (hDnn_n i w)
              have hnn_DVm : ∀ i, 0 ≤ (if T n i w = ⊤ then (0 : Real) else
                  Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) * Vm w := by
                intro i
                exact mul_nonneg (hDnn_n i w) (hVm_nn_all w)
              have hSumm_DVm : Summable (fun i => (if T n i w = ⊤ then (0 : Real) else
                  Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) * Vm w) :=
                (hSumm_n w).mul_right (Vm w)
              have hSumm_Fn : Summable (fun i => Fn i w) :=
                Summable.of_nonneg_of_le (fun i => hFn_nn i w) hFn_le_Vm hSumm_DVm
              have h1 : (∑' i, Fn i w) ≤ Vm w * (∑' i, (if T n i w = ⊤ then (0 : Real) else
                  Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) :=
                calc (∑' i, Fn i w)
                    ≤ ∑' i, ((if T n i w = ⊤ then (0 : Real) else
                      Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) * Vm w) :=
                      Summable.tsum_le_tsum hFn_le_Vm hSumm_Fn hSumm_DVm
                  _ = Vm w * (∑' i, (if T n i w = ⊤ then (0 : Real) else
                      Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) := by
                      rw [tsum_mul_right, mul_comm]
              have hc_ne : (c n : Real) ≠ 0 := ne_of_gt hcn_pos
              have hEq1 : Vm w * (∑' i, (if T n i w = ⊤ then (0 : Real) else
                  Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) =
                  (1 / (c n : Real)) * ((c n : Real) * (∑' i, (if T n i w = ⊤ then (0 : Real) else
                  Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) * Vm w) := by
                field_simp
                try ring
              have hEq2 : (1 / (c n : Real)) * ((c n : Real) * (∑' i, (if T n i w = ⊤ then (0 : Real) else
                  Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) * Vm w) =
                  (1 / (c n : Real)) * (Vn w * Vm w) := by
                have hVnw : Vn w = (c n : Real) * (∑' i, (if T n i w = ⊤ then (0 : Real) else
                    Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) := by
                  simp only [hVn]
                rw [hVnw]
              exact le_trans h1 (le_of_eq (hEq1.trans hEq2))
            exact hle
          have hIntC : Integrable (fun w => (1 / (c n : Real)) * (Vn w * Vm w)) P :=
            hCc_int.const_mul _
          exact hIntC.mono' (Measurable.tsum hFn_meas).aestronglyMeasurable hdom
        have hIntG : Integrable (fun w => (∑' j, Gm j w)) P := by
          have hdom : ∀ᵐ w ∂P, ‖(∑' j, Gm j w)‖ ≤ (1 / (c m : Real)) * (Vn w * Vm w) := by
            filter_upwards with w
            rw [Real.norm_eq_abs]
            have hnnG : 0 ≤ (∑' j, Gm j w) := tsum_nonneg fun j => hGm_nn j w
            have hnnV : 0 ≤ Vn w * Vm w :=
              mul_nonneg (hVn_nn_all w) (hVm_nn_all w)
            have hcm_pos : (0 : Real) < (c m : Real) := by exact_mod_cast hc m
            rw [abs_of_nonneg hnnG]
            have hle : (∑' j, Gm j w) ≤ (1 / (c m : Real)) * (Vn w * Vm w) := by
              have hTail_le : ∀ j, ((c n : Real) * ∑' i, if T m j w < T n i w then
                  (if T n i w = ⊤ then (0 : Real) else
                    Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) ≤ Vn w := by
                intro j
                have hle_tail : ∀ i, (if T m j w < T n i w then
                    (if T n i w = ⊤ then (0 : Real) else
                      Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) ≤
                    (if T n i w = ⊤ then (0 : Real) else
                      Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) := by
                  intro i
                  by_cases hi : T m j w < T n i w
                  · simp only [hi, if_true, le_refl]
                  · simp only [hi, if_false]
                    exact hDnn_n i w
                have hnn_tail : ∀ i, 0 ≤ (if T m j w < T n i w then
                    (if T n i w = ⊤ then (0 : Real) else
                      Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) := by
                  intro i
                  by_cases hi : T m j w < T n i w
                  · simp only [hi, if_true]
                    exact hDnn_n i w
                  · simp only [hi, if_false]
                    exact le_refl 0
                have hSumm_tail : Summable (fun i => (if T m j w < T n i w then
                    (if T n i w = ⊤ then (0 : Real) else
                      Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0)) :=
                  Summable.of_nonneg_of_le hnn_tail hle_tail (hSumm_n w)
                have hle_sum : (∑' i, if T m j w < T n i w then
                    (if T n i w = ⊤ then (0 : Real) else
                      Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) ≤
                    ∑' i, (if T n i w = ⊤ then (0 : Real) else
                      Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) :=
                  Summable.tsum_le_tsum hle_tail hSumm_tail (hSumm_n w)
                calc ((c n : Real) * ∑' i, if T m j w < T n i w then
                      (if T n i w = ⊤ then (0 : Real) else
                        Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0)
                    ≤ (c n : Real) * ∑' i, (if T n i w = ⊤ then (0 : Real) else
                      Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) :=
                      mul_le_mul_of_nonneg_left hle_sum (by positivity)
                  _ = Vn w := by simp only [hVn]
              have hGm_le_Vn : ∀ j, Gm j w ≤
                  (if T m j w = ⊤ then (0 : Real) else
                    Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) * Vn w := by
                intro j
                simp only [hGm_def]
                exact mul_le_mul_of_nonneg_left (hTail_le j) (hDnn_m j w)
              have hnn_DVn : ∀ j, 0 ≤ (if T m j w = ⊤ then (0 : Real) else
                  Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) * Vn w := by
                intro j
                exact mul_nonneg (hDnn_m j w) (hVn_nn_all w)
              have hSumm_DVn : Summable (fun j => (if T m j w = ⊤ then (0 : Real) else
                  Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) * Vn w) :=
                (hSumm_m w).mul_right (Vn w)
              have hSumm_Gm : Summable (fun j => Gm j w) :=
                Summable.of_nonneg_of_le (fun j => hGm_nn j w) hGm_le_Vn hSumm_DVn
              have h1 : (∑' j, Gm j w) ≤ Vn w * (∑' j, (if T m j w = ⊤ then (0 : Real) else
                  Real.exp (-(((T m j w).untopD 0 : NNReal) : Real)))) :=
                calc (∑' j, Gm j w)
                    ≤ ∑' j, ((if T m j w = ⊤ then (0 : Real) else
                      Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))) * Vn w) :=
                      Summable.tsum_le_tsum hGm_le_Vn hSumm_Gm hSumm_DVn
                  _ = Vn w * (∑' j, (if T m j w = ⊤ then (0 : Real) else
                      Real.exp (-(((T m j w).untopD 0 : NNReal) : Real)))) := by
                      rw [tsum_mul_right, mul_comm]
              have hc_ne : (c m : Real) ≠ 0 := ne_of_gt hcm_pos
              have hEq1 : Vn w * (∑' j, (if T m j w = ⊤ then (0 : Real) else
                  Real.exp (-(((T m j w).untopD 0 : NNReal) : Real)))) =
                  (1 / (c m : Real)) * (Vn w * ((c m : Real) * (∑' j, (if T m j w = ⊤ then (0 : Real) else
                  Real.exp (-(((T m j w).untopD 0 : NNReal) : Real)))))) := by
                field_simp
                try ring
              have hEq2 : (1 / (c m : Real)) * (Vn w * ((c m : Real) * (∑' j, (if T m j w = ⊤ then (0 : Real) else
                  Real.exp (-(((T m j w).untopD 0 : NNReal) : Real)))))) =
                  (1 / (c m : Real)) * (Vn w * Vm w) := by
                have hVmw : Vm w = (c m : Real) * (∑' j, (if T m j w = ⊤ then (0 : Real) else
                    Real.exp (-(((T m j w).untopD 0 : NNReal) : Real)))) := by
                  simp only [hVm]
                rw [hVmw]
              exact le_trans h1 (le_of_eq (hEq1.trans hEq2))
            exact hle
          have hIntC : Integrable (fun w => (1 / (c m : Real)) * (Vn w * Vm w)) P :=
            hCc_int.const_mul _
          exact hIntC.mono' (Measurable.tsum hGm_meas).aestronglyMeasurable hdom
        have hcongr : (∫ w, Vn w * Vm w ∂P) =
            (∫ w, (c n : Real) * (∑' i, Fn i w) + (c m : Real) * (∑' j, Gm j w) ∂P) := by
          apply integral_congr_ae
          filter_upwards with w
          exact hprod_eq w
        rw [hCc_def, hcongr, integral_add (hIntF.const_mul _) (hIntG.const_mul _),
          integral_const_mul, integral_const_mul]
      have hKn_eq : Kn = (c n : Real) * (∑' i, (∫ w, (((if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P)) := by
        simp only [hKn_def, tsum_mul_left]
      have hJm_eq : Jm = (c m : Real) * (∑' j, (∫ w, (((if T m j w = ⊤ then (0 : Real) else
          Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))^2) ∂P)) := by
        simp only [hJm_def, tsum_mul_left]
      have hge_n : (1 - (c m : Real)) * Kn ≤ (c n : Real) * (∑' i, (∫ w, Fn i w ∂P)) := by
        have hEq : (1 - (c m : Real)) * Kn =
            (c n : Real) * ((1 - (c m : Real)) *
              (∑' i, (∫ w, (((if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))))^2) ∂P))) := by
          rw [hKn_eq]; ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hsum_weak hcn_nn
      have hge_m : (1 - (c n : Real)) * Jm ≤ (c m : Real) * (∑' j, (∫ w, Gm j w ∂P)) := by
        have hEq : (1 - (c n : Real)) * Jm =
            (c m : Real) * ((1 - (c n : Real)) *
              (∑' j, (∫ w, (((if T m j w = ⊤ then (0 : Real) else
              Real.exp (-(((T m j w).untopD 0 : NNReal) : Real))))^2) ∂P))) := by
          rw [hJm_eq]; ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hsum_strict hcm_nn
      have hlow : Kn + Jm - (c m : Real) * Kn - (c n : Real) * Jm ≤
          (c n : Real) * (∑' i, (∫ w, Fn i w ∂P)) +
          (c m : Real) * (∑' j, (∫ w, Gm j w ∂P)) := by linarith [hge_n, hge_m]
      calc Kn + Jm - (c m : Real) * Kn - (c n : Real) * Jm
          ≤ (c n : Real) * (∑' i, (∫ w, Fn i w ∂P)) +
            (c m : Real) * (∑' j, (∫ w, Gm j w ∂P)) := hlow
        _ = (c n : Real) * (∫ w, (∑' i, Fn i w) ∂P) +
            (c m : Real) * (∫ w, (∑' j, Gm j w) ∂P) := by rw [← hinter_n, ← hinter_m]
        _ = Cc := by rw [← hCc_eq]
    have hAlg := Kyprianou.Ch06.WorkerC1.discountedMeshSecondMomentBound
      An Bm Cc Kn Jm (c n : Real) (c m : Real) hKn_le hJm_le hcn_nn hcm_nn
      hA_le hB_le hC_ge
    linarith [hAlg, hExpand]
  · intro n t
    have hZ := (hPot.2 n t)
    refine ⟨hZ.1, hZ.2, ?_⟩
    set Vn : Omega → Real := fun w => (c n : Real) * ∑' i,
      (if T n i w = ⊤ then (0 : Real) else
        Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) with hVn
    set Zn : Omega → Real := fun w => (c n : Real) * ∑' i,
      if T n i w ≤ (t : WithTop NNReal) then
        (if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0 with hZn
    set Bn : Omega → Real := fun w => (c n : Real) * ∑' i,
      if (t : WithTop NNReal) < T n i w then
        (if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0 with hBn
    have hV_int : Integrable Vn P := (hPot.1 n).1
    have hZ_int : Integrable Zn P := hZ.2
    have hSumm_all : ∀ w, Summable (fun i => (if T n i w = ⊤ then (0 : Real) else
        Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) := by
      intro w
      have h := (Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
        (fun i => T n i w) (d n) (hd n) (fun i => hstep n i w)).2.1
      exact h
    have hSplit_all := Kyprianou.Ch06.WorkerC1.meshPointwiseVZBSplit
      (fun k i w => if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real)))
      T (fun k => (c k : Real)) n t hSumm_all (fun w i => (T n i w).decidableLE _)
    have hdecomp : ∀ᵐ w ∂P, Vn w = Zn w + Bn w := by
      filter_upwards with w
      have hw := hSplit_all w
      simp only [hVn, hZn, hBn] at hw ⊢
      have hPer : ∀ i, (if T n i w ≤ (t : WithTop NNReal) then (0 : Real) else
          (if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) =
          (if (t : WithTop NNReal) < T n i w then
            (if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) := by
        intro i
        by_cases h : T n i w ≤ (t : WithTop NNReal)
        · simp only [h, if_true]
          have hnt : ¬((t : WithTop NNReal) < T n i w) := not_lt_of_ge h
          simp only [hnt, if_false]
        · simp only [h, if_false]
          have hlt : (t : WithTop NNReal) < T n i w := not_le.mp h
          simp only [hlt, if_true]
      have hSumEq : (∑' i, if T n i w ≤ (t : WithTop NNReal) then (0 : Real) else
          (if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) =
          (∑' i, if (t : WithTop NNReal) < T n i w then
            (if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) :=
        tsum_congr hPer
      rw [hSumEq] at hw
      exact hw
    have hmean : (∫ w, Vn w ∂P) = 1 := (hPot.1 n).2.2
    have hB_eq : ∀ᵐ w ∂P, Bn w = Vn w - Zn w := by
      filter_upwards [hdecomp] with w hw
      linarith [hw]
    have hB_int : Integrable Bn P := by
      have hsub := hV_int.sub hZ_int
      have heq : (Vn - Zn) =ᵐ[P] Bn := by
        filter_upwards [hB_eq] with w hw
        simp only [Pi.sub_apply]
        linarith [hw]
      exact hsub.congr heq
    have hBbound : (∫ w, Bn w ∂P) ≤ Real.exp (-((t : Real))) := by
      -- First-contact tau with full-arg tail bounds (split 21 + 0913b664).
      set tau : Omega → WithTop NNReal := fun w =>
        sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
          {r | t ≤ r ∧ r ∈ MaximumContactTimes X w}) with htau_def
      obtain ⟨hTau, hContact0⟩ :=
        Kyprianou.Ch06.WorkerC1.delayedContactInGivenFiltration
          P F X hX hF.1 hComplete hAdapted t
      have hTau' : IsStopTime F tau := by simpa [htau_def] using hTau
      have hContact : ∀ᵐ w ∂P, tau w ≠ ⊤ →
          (tau w).untopD 0 ∈ MaximumContactTimes X w := by
        filter_upwards [hContact0] with w hw hne
        have h := hw hne
        simpa [htau_def] using h.2
      have htau_ge : ∀ w, (t : WithTop NNReal) ≤ tau w := by
        intro w
        apply le_sInf
        rintro _ ⟨r, ⟨htr, _⟩, rfl⟩
        simp only
        exact_mod_cast htr
      -- Growth: (i*d_n : WithTop) ≤ T n i, as in split 21.
      have hgrow : ∀ (w : Omega) (i : Nat),
          ((i : NNReal) * d n : WithTop NNReal) ≤ T n i w := by
        intro w i
        induction i with
        | zero =>
            rw [hT0 n w]
            simp only [Nat.cast_zero, WithTop.coe_zero, zero_mul]
            exact le_rfl
        | succ j ih =>
            have hle := hstep n j w
            have hmul : (((j : NNReal) + 1) * d n : WithTop NNReal)
                = ((j : NNReal) * d n : WithTop NNReal) + (d n : WithTop NNReal) := by
              push_cast
              rw [add_mul, one_mul]
            calc (((j + 1 : Nat) : NNReal) * d n : WithTop NNReal)
                = (((j : NNReal) + 1) * d n : WithTop NNReal) := by
                  congr 1; push_cast; ring
              _ = ((j : NNReal) * d n : WithTop NNReal) + (d n : WithTop NNReal) := hmul
              _ ≤ T n j w + (d n : WithTop NNReal) := by gcongr
              _ ≤ T n (j + 1) w := hle
      have hBracket : ∀ᵐ w ∂P,
          (∀ i, (t : WithTop NNReal) < T n i w → tau w ≤ T n i w) ∧
          (∀ i, ¬((t : WithTop NNReal) < T n i w) → T n i w ≤ tau w) ∧
          (tau w ≠ ⊤ → ∃ i, (t : WithTop NNReal) < T n i w) := by
        filter_upwards [hatt] with w hw
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          by_cases hfin : T n i w = ⊤
          · rw [hfin]; exact le_top
          · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hfin
            have hmem : v ∈ MaximumContactTimes X w := by
              have h := hw n i hfin
              rw [← hv] at h
              have heq : WithTop.untopD (0 : NNReal)
                  ((v : NNReal) : WithTop NNReal) = v := rfl
              rw [heq] at h
              exact h
            have htle : t ≤ v := by
              have hlt : (t : WithTop NNReal) < ((v : NNReal) : WithTop NNReal) := by
                rw [hv]; exact hi
              exact_mod_cast le_of_lt hlt
            exact hv ▸ sInf_le ⟨v, ⟨htle, hmem⟩, rfl⟩
        · intro i hni
          exact le_trans (not_lt.mp hni) (htau_ge w)
        · intro hne
          obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hne
          have htau_eq : tau w = ((v : NNReal) : WithTop NNReal) := hv.symm
          obtain ⟨j, hj⟩ := exists_nat_gt ((v : Real) / (d n : Real))
          have hdpos : (0 : Real) < (d n : Real) := by exact_mod_cast hd n
          have hdiv : (v : Real) < (j : Real) * (d n : Real) :=
            (div_lt_iff₀ hdpos).mp hj
          have hlt_nn : v < (j : NNReal) * d n := by exact_mod_cast hdiv
          have hlt_top : ((v : NNReal) : WithTop NNReal) <
              (((j : NNReal) * d n : NNReal) : WithTop NNReal) := by
            exact_mod_cast hlt_nn
          exact ⟨j, lt_of_le_of_lt (htau_ge w)
            (lt_of_lt_of_le (by rw [htau_eq]; exact hlt_top) (hgrow w j))⟩
      have hE : ∀ s : NNReal, MeasurableSet[F s] (Set.univ ∩ {w | tau w ≤ (s : WithTop NNReal)}) := by
        intro s
        simpa using (hTau' s)
      have hpm : ∀ i, MeasurableSet {w | (t : WithTop NNReal) < T n i w} := by
        intro i
        have hle : MeasurableSet[F t] {w | T n i w ≤ (t : WithTop NNReal)} :=
          hStop n i t
        have hle_meas : MeasurableSet {w | T n i w ≤ (t : WithTop NNReal)} :=
          hF.1.2 t _ hle
        have heq : {w | (t : WithTop NNReal) < T n i w} =
            {w | T n i w ≤ (t : WithTop NNReal)}ᶜ := by
          ext w
          simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
        rw [heq]
        exact hle_meas.compl
      have hMean : ∀ k, (∫ w, (c k : Real) * ∑' i,
          (if T k i w = ⊤ then (0 : Real) else
            Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) ∂P) = 1 :=
        Kyprianou.Ch06.WorkerC1.greedyMeshUnitMeanPotential P F X hX hF
          hComplete hAdapted hIndependentOfPast d c T hd hc hclim hT0 hRec hStop hNorm
          H hHm hRawT hRestart
      have hTail := Kyprianou.Ch06.WorkerC1.greedyMeshWeightedTailBounds
        P F X hX hF hComplete hAdapted hIndependentOfPast d c T hd hc hclim
        hT0 hRec hStop hNorm H hHm hRawT hRestart hMean n tau hTau'
        hContact Set.univ MeasurableSet.univ hE
        (fun w s => (t : WithTop NNReal) < s) (fun w a b hab h => lt_of_lt_of_le h hab) hpm hBracket
        (fun _ => (1 : Real)) measurable_const (fun _ => ⟨zero_le_one, le_refl 1⟩)
      -- hTail : (1-cn)∫f(tau) ≤ ∫B ∧ ∫B ≤ ∫f(tau); f(tau) ≤ exp(-t) since tau ≥ t.
      have hf_le : ∀ᵐ w ∂P, (if tau w = ⊤ then (0 : Real) else
          Real.exp (-(((tau w).untopD 0 : NNReal) : Real))) ≤ Real.exp (-((t : Real))) := by
        filter_upwards with w
        by_cases htop : tau w = ⊤
        · simp [htop, Real.exp_nonneg]
        · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp htop
          have hle : t ≤ v := by
            have hthis := htau_ge w
            rw [← hv] at hthis
            exact_mod_cast hthis
          have hexp : (((tau w).untopD 0 : NNReal) : Real) ≥ (t : Real) := by
            rw [← hv]
            simp only [WithTop.untopD_coe]
            exact_mod_cast hle
          have htop_ne : tau w ≠ ⊤ := htop
          simp only [htop_ne, if_false, hv, WithTop.untopD_coe]
          apply Real.exp_le_exp.mpr
          have hle_real : ((t : Real)) ≤ (((v : NNReal) : Real)) := by exact_mod_cast hle
          linarith
      have hB_eq_tail : ∀ᵐ w ∂P, Bn w =
          (c n : Real) * ∑' i, (if (t : WithTop NNReal) < T n i w then
            (if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) := by
        filter_upwards with w
        simp only [hBn]
      -- Identify Bn with the B of hTail and bound ∫B ≤ exp(-t).
      have hTail_le : (∫ w, Bn w ∂P) ≤ Real.exp (-((t : Real))) := by
        have h2 := hTail.2
        simp only [Set.mem_univ, Set.setOf_true] at h2
        -- Unfold B and u=1 in h2: ∫B ≤ ∫f(tau) ≤ exp(-t).
        have hint : (∫ w in (Set.univ : Set Omega),
            (1 : Real) * ((c n : Real) * ∑' i,
              (if (t : WithTop NNReal) < T n i w then
                (if T n i w = ⊤ then (0 : Real) else
                  Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0)) ∂P)
            ≤ Real.exp (-((t : Real))) := by
          have hmono : (∫ w in (Set.univ : Set Omega),
              (1 : Real) * ((c n : Real) * ∑' i,
                (if (t : WithTop NNReal) < T n i w then
                  (if T n i w = ⊤ then (0 : Real) else
                    Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0)) ∂P)
              ≤ (∫ w, (if tau w = ⊤ then (0 : Real) else
                Real.exp (-(((tau w).untopD 0 : NNReal) : Real))) ∂P) := by
            simpa using h2
          -- Measurability of tau from stopping-time sets (Proved pattern
          -- in discountedMeshMeasurableIntegrable), then f∘tau.
          have htau_meas : Measurable tau := by
            apply measurable_of_Iic
            intro r
            cases r using WithTop.recTopCoe with
            | top => simp
            | coe r => exact hF.1.2 r _ (hTau' r)
          have hf0 : Measurable (fun s : WithTop NNReal =>
              (if s = ⊤ then (0 : Real) else
                Real.exp (-(((s.untopD 0 : NNReal) : Real))))) :=
            Measurable.ite
              (measurableSet_eq_fun measurable_id measurable_const)
              measurable_const
              (Real.continuous_exp.measurable.comp
                (NNReal.continuous_coe.measurable.comp
                  (WithTop.measurable_untopD 0)).neg)
          have hf_meas : Measurable (fun w => (if tau w = ⊤ then (0 : Real) else
              Real.exp (-(((tau w).untopD 0 : NNReal) : Real)))) :=
            hf0.comp htau_meas
          have hf_int : Integrable _ P :=
            (integrable_const (1 : Real)).mono' hf_meas.aestronglyMeasurable
              (Filter.Eventually.of_forall fun w => by
                by_cases htop : tau w = ⊤
                · simp [htop]
                · simp only [htop, if_false, Real.norm_eq_abs,
                    abs_of_nonneg (Real.exp_nonneg _)]
                  exact Real.exp_le_one_iff.mpr
                    (neg_nonpos.mpr (by positivity)))
          have hle2 : (∫ w, (if tau w = ⊤ then (0 : Real) else
              Real.exp (-(((tau w).untopD 0 : NNReal) : Real))) ∂P)
              ≤ Real.exp (-((t : Real))) := by
            calc (∫ w, (if tau w = ⊤ then (0 : Real) else
                  Real.exp (-(((tau w).untopD 0 : NNReal) : Real))) ∂P)
                ≤ ∫ _ : Omega, Real.exp (-((t : Real))) ∂P :=
                  integral_mono_ae hf_int (integrable_const _) hf_le
              _ = Real.exp (-((t : Real))) := by simp
          linarith
        simpa [hBn, one_mul, Measure.restrict_univ] using hint
      exact hTail_le
    have hLow := Kyprianou.Ch06.WorkerC1.truncatedMeanLowerBoundFromTail
      P Vn Zn Bn ((t : Real)) hV_int hZ_int hB_int hdecomp hmean hBbound
    simpa [hZn] using hLow
  · intro n m t E hE
    set Vn : Omega → Real := fun w => (c n : Real) * ∑' i,
      (if T n i w = ⊤ then (0 : Real) else
        Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) with hVn
    set Vm : Omega → Real := fun w => (c m : Real) * ∑' i,
      (if T m i w = ⊤ then (0 : Real) else
        Real.exp (-(((T m i w).untopD 0 : NNReal) : Real))) with hVm
    set Zn : Omega → Real := fun w => (c n : Real) * ∑' i,
      if T n i w ≤ (t : WithTop NNReal) then
        (if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0 with hZn
    set Zm : Omega → Real := fun w => (c m : Real) * ∑' i,
      if T m i w ≤ (t : WithTop NNReal) then
        (if T m i w = ⊤ then (0 : Real) else
          Real.exp (-(((T m i w).untopD 0 : NNReal) : Real))) else 0 with hZm
    set Bn : Omega → Real := fun w => (c n : Real) * ∑' i,
      if (t : WithTop NNReal) < T n i w then
        (if T n i w = ⊤ then (0 : Real) else
          Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0 with hBn
    set Bm : Omega → Real := fun w => (c m : Real) * ∑' i,
      if (t : WithTop NNReal) < T m i w then
        (if T m i w = ⊤ then (0 : Real) else
          Real.exp (-(((T m i w).untopD 0 : NNReal) : Real))) else 0 with hBm
    have hVn_int : Integrable Vn P := (hPot.1 n).1
    have hVm_int : Integrable Vm P := (hPot.1 m).1
    have hZn_int : Integrable Zn P := (hPot.2 n t).2
    have hZm_int : Integrable Zm P := (hPot.2 m t).2
    have hSumm_n : ∀ w, Summable (fun i => (if T n i w = ⊤ then (0 : Real) else
        Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) := by
      intro w
      have h := (Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
        (fun i => T n i w) (d n) (hd n) (fun i => hstep n i w)).2.1
      exact h
    have hSplit_n := Kyprianou.Ch06.WorkerC1.meshPointwiseVZBSplit
      (fun k i w => if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real)))
      T (fun k => (c k : Real)) n t hSumm_n (fun w i => (T n i w).decidableLE _)
    have hB_eq_n : ∀ᵐ w ∂P, Vn w = Zn w + Bn w := by
      filter_upwards with w
      have hw := hSplit_n w
      simp only [hVn, hZn, hBn] at hw ⊢
      have hPer : ∀ i, (if T n i w ≤ (t : WithTop NNReal) then (0 : Real) else
          (if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) =
          (if (t : WithTop NNReal) < T n i w then
            (if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) := by
        intro i
        by_cases h : T n i w ≤ (t : WithTop NNReal)
        · simp only [h, if_true]
          have hnt : ¬((t : WithTop NNReal) < T n i w) := not_lt_of_ge h
          simp only [hnt, if_false]
        · simp only [h, if_false]
          have hlt : (t : WithTop NNReal) < T n i w := not_le.mp h
          simp only [hlt, if_true]
      have hSumEq : (∑' i, if T n i w ≤ (t : WithTop NNReal) then (0 : Real) else
          (if T n i w = ⊤ then (0 : Real) else
            Real.exp (-(((T n i w).untopD 0 : NNReal) : Real)))) =
          (∑' i, if (t : WithTop NNReal) < T n i w then
            (if T n i w = ⊤ then (0 : Real) else
              Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) else 0) :=
        tsum_congr hPer
      rw [hSumEq] at hw
      exact hw
    have hSumm_m : ∀ w, Summable (fun i => (if T m i w = ⊤ then (0 : Real) else
        Real.exp (-(((T m i w).untopD 0 : NNReal) : Real)))) := by
      intro w
      have h := (Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
        (fun i => T m i w) (d m) (hd m) (fun i => hstep m i w)).2.1
      exact h
    have hSplit_m := Kyprianou.Ch06.WorkerC1.meshPointwiseVZBSplit
      (fun k i w => if T k i w = ⊤ then (0 : Real) else
        Real.exp (-(((T k i w).untopD 0 : NNReal) : Real)))
      T (fun k => (c k : Real)) m t hSumm_m (fun w i => (T m i w).decidableLE _)
    have hB_eq_m : ∀ᵐ w ∂P, Vm w = Zm w + Bm w := by
      filter_upwards with w
      have hw := hSplit_m w
      simp only [hVm, hZm, hBm] at hw ⊢
      have hPer : ∀ i, (if T m i w ≤ (t : WithTop NNReal) then (0 : Real) else
          (if T m i w = ⊤ then (0 : Real) else
            Real.exp (-(((T m i w).untopD 0 : NNReal) : Real)))) =
          (if (t : WithTop NNReal) < T m i w then
            (if T m i w = ⊤ then (0 : Real) else
              Real.exp (-(((T m i w).untopD 0 : NNReal) : Real))) else 0) := by
        intro i
        by_cases h : T m i w ≤ (t : WithTop NNReal)
        · simp only [h, if_true]
          have hnt : ¬((t : WithTop NNReal) < T m i w) := not_lt_of_ge h
          simp only [hnt, if_false]
        · simp only [h, if_false]
          have hlt : (t : WithTop NNReal) < T m i w := not_le.mp h
          simp only [hlt, if_true]
      have hSumEq : (∑' i, if T m i w ≤ (t : WithTop NNReal) then (0 : Real) else
          (if T m i w = ⊤ then (0 : Real) else
            Real.exp (-(((T m i w).untopD 0 : NNReal) : Real)))) =
          (∑' i, if (t : WithTop NNReal) < T m i w then
            (if T m i w = ⊤ then (0 : Real) else
              Real.exp (-(((T m i w).untopD 0 : NNReal) : Real))) else 0) :=
        tsum_congr hPer
      rw [hSumEq] at hw
      exact hw
    have hBn_int : Integrable Bn P :=
      ((hVn_int.sub hZn_int).congr (by
        filter_upwards [hB_eq_n] with w hw
        simp only [Pi.sub_apply]
        linarith [hw]))
    have hBm_int : Integrable Bm P :=
      ((hVm_int.sub hZm_int).congr (by
        filter_upwards [hB_eq_m] with w hw
        simp only [Pi.sub_apply]
        linarith [hw]))
    have hEbase : MeasurableSet E := hF.1.2 t E hE
    -- Common first-contact clock for both meshes (same t).
    set tauE : Omega → WithTop NNReal := fun w =>
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | t ≤ r ∧ r ∈ MaximumContactTimes X w}) with htauE_def
    obtain ⟨hTauE, hContactE0⟩ :=
      Kyprianou.Ch06.WorkerC1.delayedContactInGivenFiltration
        P F X hX hF.1 hComplete hAdapted t
    have hTauE' : IsStopTime F tauE := by simpa [htauE_def] using hTauE
    have hContactE : ∀ᵐ w ∂P, tauE w ≠ ⊤ →
        (tauE w).untopD 0 ∈ MaximumContactTimes X w := by
      filter_upwards [hContactE0] with w hw hne
      have h := hw hne
      simpa [htauE_def] using h.2
    have htauE_ge : ∀ w, (t : WithTop NNReal) ≤ tauE w := by
      intro w
      apply le_sInf
      rintro _ ⟨r, ⟨htr, _⟩, rfl⟩
      simp only
      exact_mod_cast htr
    have hMeanE : ∀ k, (∫ w, (c k : Real) * ∑' i,
        (if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))) ∂P) = 1 :=
      Kyprianou.Ch06.WorkerC1.greedyMeshUnitMeanPotential P F X hX hF
        hComplete hAdapted hIndependentOfPast d c T hd hc hclim hT0 hRec hStop hNorm
        H hHm hRawT hRestart
    -- Bracketing for mesh n and mesh m (split-21 pattern, compact).
    have hgrowE : ∀ (k : Nat) (w : Omega) (i : Nat),
        ((i : NNReal) * d k : WithTop NNReal) ≤ T k i w := by
      intro k w i
      induction i with
      | zero =>
          rw [hT0 k w]
          simp only [Nat.cast_zero, WithTop.coe_zero, zero_mul]
          exact le_rfl
      | succ j ih =>
          have hle := hstep k j w
          have hmul : (((j : NNReal) + 1) * d k : WithTop NNReal)
              = ((j : NNReal) * d k : WithTop NNReal) + (d k : WithTop NNReal) := by
            push_cast
            rw [add_mul, one_mul]
          calc (((j + 1 : Nat) : NNReal) * d k : WithTop NNReal)
              = (((j : NNReal) + 1) * d k : WithTop NNReal) := by
                congr 1; push_cast; ring
            _ = ((j : NNReal) * d k : WithTop NNReal) + (d k : WithTop NNReal) := hmul
            _ ≤ T k j w + (d k : WithTop NNReal) := by gcongr
            _ ≤ T k (j + 1) w := hle
    have hbracket : ∀ (k : Nat), ∀ᵐ w ∂P,
        (∀ i, (t : WithTop NNReal) < T k i w → tauE w ≤ T k i w) ∧
        (∀ i, ¬((t : WithTop NNReal) < T k i w) → T k i w ≤ tauE w) ∧
        (tauE w ≠ ⊤ → ∃ i, (t : WithTop NNReal) < T k i w) := by
      intro k
      filter_upwards [hatt] with w hw
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        by_cases hfin : T k i w = ⊤
        · rw [hfin]; exact le_top
        · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hfin
          have hmem : v ∈ MaximumContactTimes X w := by
            have h := hw k i hfin
            rw [← hv] at h
            have heq : WithTop.untopD (0 : NNReal)
                ((v : NNReal) : WithTop NNReal) = v := rfl
            rw [heq] at h
            exact h
          have htle : t ≤ v := by
            have hlt : (t : WithTop NNReal) < ((v : NNReal) : WithTop NNReal) := by
              rw [hv]; exact hi
            exact_mod_cast le_of_lt hlt
          exact hv ▸ sInf_le ⟨v, ⟨htle, hmem⟩, rfl⟩
      · intro i hni
        exact le_trans (not_lt.mp hni) (htauE_ge w)
      · intro hne
        obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hne
        have htau_eq : tauE w = ((v : NNReal) : WithTop NNReal) := hv.symm
        obtain ⟨j, hj⟩ := exists_nat_gt ((v : Real) / (d k : Real))
        have hdpos : (0 : Real) < (d k : Real) := by exact_mod_cast hd k
        have hdiv : (v : Real) < (j : Real) * (d k : Real) :=
          (div_lt_iff₀ hdpos).mp hj
        have hlt_nn : v < (j : NNReal) * d k := by exact_mod_cast hdiv
        have hlt_top : ((v : NNReal) : WithTop NNReal) <
            (((j : NNReal) * d k : NNReal) : WithTop NNReal) := by
          exact_mod_cast hlt_nn
        exact ⟨j, lt_of_le_of_lt (htauE_ge w)
          (lt_of_lt_of_le (by rw [htau_eq]; exact hlt_top) (hgrowE k w j))⟩
    have hpmE : ∀ (k : Nat) (i : Nat),
        MeasurableSet {w | (t : WithTop NNReal) < T k i w} := by
      intro k i
      have hle : MeasurableSet[F t] {w | T k i w ≤ (t : WithTop NNReal)} :=
        hStop k i t
      have hle_meas : MeasurableSet {w | T k i w ≤ (t : WithTop NNReal)} :=
        hF.1.2 t _ hle
      have heq : {w | (t : WithTop NNReal) < T k i w} =
          {w | T k i w ≤ (t : WithTop NNReal)}ᶜ := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
      rw [heq]
      exact hle_meas.compl
    -- Restriction of E to tail sets stays in-filtration.
    have hEcond : ∀ s : NNReal,
        MeasurableSet[F s] (E ∩ {w | tauE w ≤ (s : WithTop NNReal)}) := by
      intro s
      by_cases hle : t ≤ s
      · have hE_s : MeasurableSet[F s] E := hF.1.1 hle _ hE
        have htau_s : MeasurableSet[F s] {w | tauE w ≤ (s : WithTop NNReal)} :=
          hTauE' s
        exact hE_s.inter htau_s
      · push_neg at hle
        have hempty : {w | tauE w ≤ (s : WithTop NNReal)} = ∅ := by
          ext w
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro hcon
          have hge := htauE_ge w
          have hts : (t : WithTop NNReal) ≤ (s : WithTop NNReal) :=
            le_trans hge hcon
          have : t ≤ s := by exact_mod_cast hts
          exact absurd this (not_le.mpr hle)
        rw [hempty, Set.inter_empty]
        exact @MeasurableSet.empty _ (F s)
    have hTailEn := Kyprianou.Ch06.WorkerC1.greedyMeshWeightedTailBounds
      P F X hX hF hComplete hAdapted hIndependentOfPast d c T hd hc hclim
      hT0 hRec hStop hNorm H hHm hRawT hRestart hMeanE n tauE hTauE'
      hContactE E hEbase hEcond
      (fun w s => (t : WithTop NNReal) < s)
      (fun w a b hab h => lt_of_lt_of_le h hab) (hpmE n) (hbracket n)
      (fun _ => (1 : Real)) measurable_const (fun _ => ⟨zero_le_one, le_refl 1⟩)
    have hTailEm := Kyprianou.Ch06.WorkerC1.greedyMeshWeightedTailBounds
      P F X hX hF hComplete hAdapted hIndependentOfPast d c T hd hc hclim
      hT0 hRec hStop hNorm H hHm hRawT hRestart hMeanE m tauE hTauE'
      hContactE E hEbase hEcond
      (fun w s => (t : WithTop NNReal) < s)
      (fun w a b hab h => lt_of_lt_of_le h hab) (hpmE m) (hbracket m)
      (fun _ => (1 : Real)) measurable_const (fun _ => ⟨zero_le_one, le_refl 1⟩)
    -- Common tail F and its integrability.
    have htauE_meas : Measurable tauE := by
      apply measurable_of_Iic
      intro r
      cases r using WithTop.recTopCoe with
      | top => simp
      | coe r => exact hF.1.2 r _ (hTauE' r)
    have hfE0 : Measurable (fun s : WithTop NNReal =>
        (if s = ⊤ then (0 : Real) else
          Real.exp (-(((s.untopD 0 : NNReal) : Real))))) :=
      Measurable.ite
        (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const
        (Real.continuous_exp.measurable.comp
          (NNReal.continuous_coe.measurable.comp
            (WithTop.measurable_untopD 0)).neg)
    have hfE_meas : Measurable (fun w => (if tauE w = ⊤ then (0 : Real) else
        Real.exp (-(((tauE w).untopD 0 : NNReal) : Real)))) :=
      hfE0.comp htauE_meas
    have hfE_int : Integrable _ P :=
      (integrable_const (1 : Real)).mono' hfE_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by
          by_cases htop : tauE w = ⊤
          · simp [htop]
          · simp only [htop, if_false, Real.norm_eq_abs,
              abs_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (by positivity)))
    have hF_int_E := hfE_int
    -- Both tails are within cn/cm of the common F on E.
    have hBnF : |∫ w in E, Bn w ∂P - ∫ w in E,
        (if tauE w = ⊤ then (0 : Real) else
          Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P|
        ≤ (c n : Real) * P.real E := by
      have h2n := hTailEn.2
      have h1n := hTailEn.1
      simp only [Set.mem_univ, Set.setOf_true] at h1n h2n
      have hnn : (0 : Real) ≤ ∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P :=
        setIntegral_nonneg hEbase (fun w _ => by
          by_cases htop : tauE w = ⊤
          · simp [htop]
          · simp only [htop, if_false]; positivity)
      have hle_nn : (0 : Real) ≤ (c n : Real) := by positivity
      have hPE_nn : (0 : Real) ≤ P.real E := (P E).toReal_nonneg
      have hup : (∫ w in E, Bn w ∂P) ≤ (∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P) := by
        have h := h2n
        simp only [hBn, one_mul] at h ⊢
        exact h
      have hlow : (1 - (c n : Real)) * (∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P)
          ≤ ∫ w in E, Bn w ∂P := by
        have h := h1n
        simp only [hBn, one_mul] at h ⊢
        exact h
      have hmul_nn : (0 : Real) ≤ (c n : Real) * P.real E :=
        mul_nonneg hle_nn hPE_nn
      have hnn' : (0 : Real) ≤ ∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P := hnn
      have hf_le_one : ∀ w, (if tauE w = ⊤ then (0 : Real) else
          Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ≤ 1 := by
        intro w
        by_cases htop : tauE w = ⊤
        · simp [htop]
        · simp only [htop, if_false]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hF_le_p : (∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P) ≤ P.real E := by
        calc (∫ w in E,
            (if tauE w = ⊤ then (0 : Real) else
              Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P)
            ≤ ∫ w in E, (1 : Real) ∂P := by
              apply setIntegral_mono_on hfE_int.integrableOn
                (integrable_const 1).integrableOn hEbase
              intro w _; exact hf_le_one w
          _ = P.real E := by simp [Measure.real]
      have hmul_le : (c n : Real) * (∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P)
          ≤ (c n : Real) * P.real E :=
        mul_le_mul_of_nonneg_left hF_le_p hle_nn
      rw [abs_le]
      constructor
      · linarith [hup, hlow, hnn', hle_nn, hPE_nn, hmul_nn, hF_le_p, hmul_le]
      · linarith [hup, hlow, hnn', hle_nn, hPE_nn, hmul_nn, hF_le_p, hmul_le]
    have hBmF : |∫ w in E, Bm w ∂P - ∫ w in E,
        (if tauE w = ⊤ then (0 : Real) else
          Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P|
        ≤ (c m : Real) * P.real E := by
      have h2m := hTailEm.2
      have h1m := hTailEm.1
      simp only [Set.mem_univ, Set.setOf_true] at h1m h2m
      have hnn : (0 : Real) ≤ ∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P :=
        setIntegral_nonneg hEbase (fun w _ => by
          by_cases htop : tauE w = ⊤
          · simp [htop]
          · simp only [htop, if_false]; positivity)
      have hle_mm : (0 : Real) ≤ (c m : Real) := by positivity
      have hPE_nn : (0 : Real) ≤ P.real E := (P E).toReal_nonneg
      have hup : (∫ w in E, Bm w ∂P) ≤ (∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P) := by
        have h := h2m
        simp only [hBm, one_mul] at h ⊢
        exact h
      have hlow : (1 - (c m : Real)) * (∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P)
          ≤ ∫ w in E, Bm w ∂P := by
        have h := h1m
        simp only [hBm, one_mul] at h ⊢
        exact h
      have hmul_nn : (0 : Real) ≤ (c m : Real) * P.real E :=
        mul_nonneg hle_mm hPE_nn
      have hnn' : (0 : Real) ≤ ∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P := hnn
      have hf_le_one : ∀ w, (if tauE w = ⊤ then (0 : Real) else
          Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ≤ 1 := by
        intro w
        by_cases htop : tauE w = ⊤
        · simp [htop]
        · simp only [htop, if_false]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hF_le_p : (∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P) ≤ P.real E := by
        calc (∫ w in E,
            (if tauE w = ⊤ then (0 : Real) else
              Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P)
            ≤ ∫ w in E, (1 : Real) ∂P := by
              apply setIntegral_mono_on hfE_int.integrableOn
                (integrable_const 1).integrableOn hEbase
              intro w _; exact hf_le_one w
          _ = P.real E := by simp [Measure.real]
      have hmul_le : (c m : Real) * (∫ w in E,
          (if tauE w = ⊤ then (0 : Real) else
            Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))) ∂P)
          ≤ (c m : Real) * P.real E :=
        mul_le_mul_of_nonneg_left hF_le_p hle_mm
      rw [abs_le]
      constructor
      · linarith [hup, hlow, hnn', hle_mm, hPE_nn, hmul_nn, hF_le_p, hmul_le]
      · linarith [hup, hlow, hnn', hle_mm, hPE_nn, hmul_nn, hF_le_p, hmul_le]
    have hC := Kyprianou.Ch06.WorkerC1.meshComparisonFromCommonTail
      P Vn Vm Zn Zm Bn Bm
      (fun w => (if tauE w = ⊤ then (0 : Real) else
        Real.exp (-(((tauE w).untopD 0 : NNReal) : Real))))
      (c n : Real) (c m : Real) E hEbase
      hVn_int hVm_int hZn_int hZm_int hBn_int hBm_int
      hF_int_E hB_eq_n hB_eq_m hBnF hBmF
    linarith [hC]
