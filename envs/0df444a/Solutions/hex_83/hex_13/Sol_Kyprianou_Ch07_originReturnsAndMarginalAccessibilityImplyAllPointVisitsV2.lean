-- Prove2me | solution 1 for Kyprianou.Ch07.originReturnsAndMarginalAccessibilityImplyAllPointVisitsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:48:51.436603+00:00
-- url     : https://prove2.me/submissions/a93388c7-cb87-4e27-82bd-2b76b6cfbde2

import Theorems.hex_e6.hex_cc.Thm_Kyprianou_Ch07_completedLawsGiveDeterministicRestartV2
import Theorems.hex_8a.hex_e5.Thm_Kyprianou_Ch07_finiteFirstOccurrenceDisjointCoverV2
import Theorems.hex_34.hex_62.Thm_Kyprianou_Ch07_firstSuccessfulTrialLowerBoundV2
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Theorems.hex_3e.hex_ed.Thm_Kyprianou_Ch07_countableVisitBoundFromFiniteSortedTestsV2
import Theorems.hex_e0.hex_d9.Thm_Kyprianou_Ch07_rightContinuousVisitsReadOnDenseTimesV2
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch07

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (h0 : ∀ᵐ w ∂P, ∀ a : ℝ, 0 < a →
      ∀ T : NNReal, ∃ t ≥ T, |X t w| < a)
    (hAcc : ∀ x ε : ℝ, 0 < ε → ∃ t : NNReal, 0 < P {w | |X t w - x| < ε}) :
    ∀ x : ℝ, ∀ᵐ w ∂P, ∀ epsilon : ℝ, 0 < epsilon →
      ∀ T : NNReal, ∃ t ≥ T, |X t w - x| < epsilon := by
  have decreasingFailureEventsHaveNullIntersectionV2
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n)) (hmono : Antitone B)
      (p : ENNReal) (hp : 0 < p)
      (hgood : ∀ n, p * P (B n) ≤ P (B n \ (⋂ k, B k))) :
      P (⋂ k, B k) = 0 := by
    let A := ⋂ k, B k
    let D (n : ℕ) := B n \ A
    have hd : Antitone D := by
      intro n m hnm w hw
      exact ⟨hmono hnm hw.1,hw.2⟩
    have hm (n : ℕ) : MeasurableSet (D n) := (hB n).diff (MeasurableSet.iInter hB)
    have hu : (⋂ n, D n) = ∅ := by
      ext w
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hw
      exact (hw 0).2 (mem_iInter.mpr (fun n => (hw n).1))
    have hle : p * P A ≤ ⨅ n, P (D n) := by
      apply le_iInf
      intro n
      exact (mul_le_mul' le_rfl (measure_mono (iInter_subset B n))).trans (hgood n)
    rw [← hd.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top P _⟩,
      hu, measure_empty] at hle
    have hzero : p * P A = 0 := le_antisymm hle zero_le
    exact (mul_eq_zero.mp hzero).resolve_left hp.ne'


  have finiteGridOriginVisitGivesLaterPointHitV2
      {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (X : NNReal → Ω → ℝ)
      (hX : ∀ t, @Measurable Ω ℝ (F t) _ (X t))
      (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
        Measure.map (fun w u => X (s + u) w - X s w) (P.restrict B) =
          P B • Measure.map (fun w u => X u w) P)
      (T lag : NNReal) (r x : ℝ)
      (D : Set Ω) (hD : MeasurableSet[F T] D)
      (n : ℕ) (s : Fin n → NNReal) (hs : StrictMono s) (hTs : ∀ i, T ≤ s i) :
      P {w | |X lag w - x| < r} * P {w | w ∈ D ∧ ∃ i : Fin n, |X (s i) w| < r} ≤
        P {w | w ∈ D ∧ ∃ t ≥ T, |X t w - x| < r + r} := by
    classical
    let C : Set (NNReal → ℝ) := {f | |f lag - x| < r}
    have hEv : Measurable (fun f : NNReal → ℝ => f lag) := measurable_pi_apply lag
    have hC : MeasurableSet C := measurableSet_lt (continuous_abs.measurable.comp (hEv.sub_const x)) measurable_const
    let H (i : Fin n) : Set Ω := {w | |X (s i) w| < r}
    have hF (t : NNReal) : Measurable (X t) := (hX t).mono (F.le t) le_rfl
    have hHt (i j : Fin n) (hj : j ≤ i) : MeasurableSet[F (s i)] (H j) := by
      have he : H j = (X (s j)) ⁻¹' Ioo (-r) r := by
        ext w
        change |X (s j) w| < r ↔ -r < X (s j) w ∧ X (s j) w < r
        exact abs_lt
      rw [he]
      exact F.mono (hs.monotone hj) _ ((hX (s j)) measurableSet_Ioo)
    have hH i : MeasurableSet (H i) := F.le _ _ (hHt i i le_rfl)
    let A (i : Fin n) : Set Ω := {w | w ∈ H i ∧ ∀ j < i, w ∉ H j}
    obtain ⟨hA, hdis, hU⟩ := finiteFirstOccurrenceDisjointCoverV2 n H hH
    have hAf (i : Fin n) : MeasurableSet[F (s i)] (A i) := by
      have he : A i = H i ∩ ⋂ j : {j : Fin n // j < i}, (H j.val)ᶜ := by
        ext w
        simp [A]
      rw [he]
      exact (hHt i i le_rfl).inter (MeasurableSet.iInter fun j =>
        (hHt i j.val j.property.le).compl)
    let A' (i : Fin n) := D ∩ A i
    have hAf' (i : Fin n) : MeasurableSet[F (s i)] (A' i) :=
      (F.mono (hTs i) _ hD).inter (hAf i)
    have hAm' (i : Fin n) : MeasurableSet (A' i) := F.le _ _ (hAf' i)
    have hdis' : Pairwise fun i j => Disjoint (A' i) (A' j) :=
      fun i j hij => (hdis hij).mono inter_subset_right inter_subset_right
    let Y (i : Fin n) (w : Ω) (u : NNReal) := X (s i + u) w - X (s i) w
    have hY (i : Fin n) : Measurable (Y i) :=
      measurable_pi_lambda _ (fun u => (hF (s i + u)).sub (hF (s i)))
    let B (i : Fin n) : Set Ω := (Y i) ⁻¹' C
    have hB (i : Fin n) : MeasurableSet (B i) := hY i hC
    let p := P {w | (fun u => X u w) ∈ C}
    have hcond (i : Fin n) : P (A' i ∩ B i) = p * P (A' i) := by
      have hh := congrArg (fun μ : Measure (NNReal → ℝ) => μ C) (hDet (s i) (A' i) (hAf' i))
      have hpath : Measurable (fun w u => X u w) := measurable_pi_lambda _ hF
      rw [Measure.map_apply (hY i) hC,
        Measure.restrict_apply (hB i), Measure.smul_apply, Measure.map_apply hpath hC] at hh
      change P (B i ∩ A' i) = P (A' i) • p at hh
      simpa only [inter_comm, smul_eq_mul, mul_comm] using hh
    have heq : {w : Ω | w ∈ D ∧ ∃ i : Fin n, |X (s i) w| < r} = ⋃ i, A' i := by
      ext w
      have he : (∃ i : Fin n, |X (s i) w| < r) ↔ w ∈ ⋃ i, A i := by
        rw [hU]
        simp [H]
      simp only [Set.mem_ofPred_eq, he, Set.mem_iUnion, A', Set.mem_inter_iff]
      constructor
      · rintro ⟨h, i, hi⟩
        exact ⟨i, h, hi⟩
      · rintro ⟨i, h, hi⟩
        exact ⟨h, i, hi⟩
    rw [heq]
    apply firstSuccessfulTrialLowerBoundV2 P A' B _ p hAm' hB hdis' hcond
    intro i w hw
    have hlocal : |X (s i) w| < r := hw.1.2.1
    have hshift : |X (s i + lag) w - X (s i) w - x| < r := hw.2
    refine ⟨hw.1.1, s i + lag, (hTs i).trans (le_add_of_nonneg_right (zero_le : 0 ≤ lag)), ?_⟩
    calc
      |X (s i + lag) w - x| = |X (s i + lag) w - X (s i) w - x + X (s i) w| := by ring_nf
      _ ≤ |X (s i + lag) w - X (s i) w - x| + |X (s i) w| := abs_add_le _ _
      _ < r + r := add_lt_add hshift hlocal



  have recurrentOriginHitsFixedTargetFromDeterministicRestartV2
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (X : NNReal → Ω → ℝ)
      (hX : ∀ t, @Measurable Ω ℝ (F t) _ (X t))
      (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
      (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
        Measure.map (fun w u => X (s + u) w - X s w) (P.restrict B) =
          P B • Measure.map (fun w u => X u w) P)
      (x r : ℝ) (lag R : NNReal)
      (hRet : ∀ᵐ w ∂P, ∀ T : NNReal, ∃ t ≥ T, |X t w| < r)
      (hp : 0 < P {w | |X lag w - x| < r}) :
      ∀ᵐ w ∂P, ∃ t ≥ R, |X t w - x| < r+r := by
    classical
    let q : ℕ → NNReal := TopologicalSpace.denseSeq NNReal
    have hq : Dense (Set.range q) := TopologicalSpace.denseRange_denseSeq NNReal
    let T (n : ℕ) : NNReal := R + (n : NNReal)
    have hT (n : ℕ) : R ≤ T n := le_add_of_nonneg_right (zero_le : 0 ≤ (n : NNReal))
    have hTm : Monotone T := by
      intro n m hnm
      exact add_le_add_right (by exact_mod_cast hnm : (n : NNReal) ≤ (m : NNReal)) R
    let B (n : ℕ) : Set Ω := {w | ∀ k : ℕ, R ≤ q k → q k ≤ T n → r+r ≤ |X (q k) w-x|}
    have hBm : Antitone B := by
      intro n m hnm w hw k hk hkn
      exact hw k hk (hkn.trans (hTm hnm))
    have hBf (n : ℕ) : MeasurableSet[F (T n)] (B n) := by
      have he : B n = ⋂ k : {k : ℕ // R ≤ q k ∧ q k ≤ T n},
          (X (q k.val)) ⁻¹' (Ioo (x-(r+r)) (x+(r+r)))ᶜ := by
        ext w
        simp only [B,Set.mem_ofPred_eq,Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_Ioo, Subtype.forall]
        constructor
        · intro h k hk hh
          have h' : |X (q k) w-x| < r+r := by
            apply abs_lt.mpr
            constructor <;> linarith [hh.1,hh.2]
          exact (not_lt_of_ge (h k hk.1 hk.2)) h'
        · intro h k hk ht
          by_contra! h'
          have h'' := abs_lt.mp h'
          exact h k ⟨hk,ht⟩ ⟨by linarith [h''.1],by linarith [h''.2]⟩
      rw [he]
      apply MeasurableSet.iInter
      intro k
      exact F.mono k.property.2 _ ((hX (q k.val)) measurableSet_Ioo.compl)
    have hBA (n : ℕ) : MeasurableSet (B n) := F.le _ _ (hBf n)
    let A : Set Ω := ⋂ n, B n
    have hA : A = {w | ¬ ∃ k : ℕ, R ≤ q k ∧ |X (q k) w - x| < r+r} := by
      ext w
      simp only [A,B,Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro h ⟨k,hk,hlt⟩
        obtain ⟨n,hn⟩ := exists_nat_gt (q k)
        have hn' : q k ≤ T n :=
          hn.le.trans (by exact le_add_of_nonneg_left (zero_le : 0 ≤ R))
        exact (not_lt_of_ge (h n k hk hn')) hlt
      · intro h n k hk hn
        exact le_of_not_gt (fun hh => h ⟨k,hk,hh⟩)
    let p := P {w | |X lag w-x| < r}
    have hnull : P A = 0 := by
      apply decreasingFailureEventsHaveNullIntersectionV2 P B hBA hBm p hp
      intro n
      let H (t : NNReal) : Set Ω := {w | w ∈ B n ∧ |X t w| < r}
      have hH (t : NNReal) : MeasurableSet (H t) :=
        (hBA n).inter (measurableSet_lt (continuous_abs.measurable.comp ((hX t).mono (F.le t) le_rfl)) measurable_const)
      let G : Set Ω := {w | w ∈ B n ∧ ∃ t ≥ T n, |X t w-x| < r+r}
      have hfg (k : ℕ) (grid : Fin k → NNReal) (hm : StrictMono grid)
          (ht : ∀ i, T n ≤ grid i) :
          p * P {w | ∃ i : Fin k, w ∈ H (grid i)} ≤ P G := by
        have he : {w | ∃ i : Fin k, w ∈ H (grid i)} =
            {w | w ∈ B n ∧ ∃ i : Fin k, |X (grid i) w| < r} := by
          ext w
          simp only [Set.mem_ofPred_eq, H]
          constructor
          · rintro ⟨i,hw,hi⟩; exact ⟨hw,i,hi⟩
          · rintro ⟨hw,i,hi⟩; exact ⟨i,hw,hi⟩
        rw [he]
        exact finiteGridOriginVisitGivesLaterPointHitV2 P F X hX hDet (T n) lag r x
          (B n) (hBf n) k grid hm ht
      have hcg := countableVisitBoundFromFiniteSortedTestsV2 P q H (T n) p (P G) hH hfg
      have hqRet : ∀ᵐ w ∂P, ∃ i : ℕ, T n ≤ q i ∧ |X (q i) w| < r := by
        have he := rightContinuousVisitsReadOnDenseTimesV2 P X hRC q hq (T n) r
        filter_upwards [he,hRet] with w hw h
        change (∃ t ≥ T n, |X t w| < r) = (∃ i : ℕ, T n ≤ q i ∧ |X (q i) w| < r) at hw
        exact Eq.mp hw (h (T n))
      have hcong : {w : Ω | ∃ i : ℕ, T n ≤ q i ∧ w ∈ H (q i)} =ᵐ[P] B n := by
        filter_upwards [hqRet] with w hw
        change (∃ i : ℕ, T n ≤ q i ∧ w ∈ B n ∧ |X (q i) w| < r) = (w ∈ B n)
        apply propext
        constructor
        · rintro ⟨_,_,hB,_⟩; exact hB
        · intro hB
          obtain ⟨i,hi,hr⟩ := hw
          exact ⟨i,hi,hB,hr⟩
      rw [measure_congr hcong] at hcg
      refine hcg.trans (measure_mono_ae ?_)
      have he := rightContinuousVisitsReadOnDenseTimesV2 P (fun t w => X t w-x)
        (hRC.mono (fun w hw t => (hw t).sub continuousWithinAt_const)) q hq R (r+r)
      filter_upwards [he] with w hw hG
      change (∃ t ≥ R, |X t w-x| < r+r) = (∃ i : ℕ, R ≤ q i ∧ |X (q i) w-x| < r+r) at hw
      obtain ⟨hBw,t,ht,hr⟩ := hG
      refine ⟨hBw,?_⟩
      intro hAw
      change w ∈ A at hAw
      rw [hA] at hAw
      exact hAw (Eq.mp hw ⟨t,(hT n).trans ht,hr⟩)
    have hae : ∀ᵐ w ∂P, ∃ i : ℕ, R ≤ q i ∧ |X (q i) w-x| < r+r := by
      rw [ae_iff, ← hA]
      exact hnull
    filter_upwards [hae] with w ⟨i,hi,hr⟩
    exact ⟨q i,hi,hr⟩
  classical
  let E := NullMeasurableSpace Ω P
  let Q : Measure E := P.completion
  letI : IsProbabilityMeasure Q := ⟨by
    change P Set.univ = 1
    exact measure_univ⟩
  obtain ⟨Y,F,hAdapt,hYX,hzero,hRC,hDet⟩ := completedLawsGiveDeterministicRestartV2 P X hX
  intro x
  let r (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have hr n : 0 < r n := by dsimp [r]; positivity
  have hbound (n k : ℕ) : ∀ᵐ w ∂Q, ∃ t ≥ (k:NNReal), |Y t w-x| < r n+r n := by
    obtain ⟨lag,hp⟩ := hAcc x (r n) (hr n)
    have hpy : 0 < Q {w | |Y lag w-x| < r n} := by
      have he : Q {w | |Y lag w-x| < r n} = P {w | |X lag w-x| < r n} := by
        change Q {w | |Y lag w-x| < r n} = Q {w | |X lag w-x| < r n}
        apply measure_congr
        filter_upwards [hYX] with w hw
        change (|Y lag w-x| < r n) = (|X lag w-x| < r n)
        rw [hw lag]
      rwa [he]
    have hr0 : ∀ᵐ w ∂Q, ∀ T : NNReal, ∃ t ≥ T, |Y t w| < r n := by
      have hQ0 : ∀ᵐ w ∂Q, ∀ a : ℝ, 0 < a → ∀ T : NNReal, ∃ t ≥ T, |X t w| < a := h0
      filter_upwards [hQ0,hYX] with w hw he
      simpa only [he] using hw (r n) (hr n)
    exact recurrentOriginHitsFixedTargetFromDeterministicRestartV2 Q F Y hAdapt hRC hDet
      x (r n) lag k hr0 hpy
  have hall : ∀ᵐ w ∂Q, ∀ n k : ℕ, ∃ t ≥ (k:NNReal), |Y t w-x| < r n+r n :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (hbound n))
  change ∀ᵐ w ∂Q, ∀ epsilon : ℝ, 0 < epsilon → ∀ T : NNReal, ∃ t ≥ T, |X t w - x| < epsilon
  filter_upwards [hall,hYX] with w hw he epsilon heps T
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / epsilon)
  obtain ⟨k,hk⟩ := exists_nat_ge T
  obtain ⟨t,ht,hd⟩ := hw n k
  have hh : r n+r n < epsilon := by
    change 1 / ((n:ℝ)+1) + 1 / ((n:ℝ)+1) < epsilon
    rw [← add_div]
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    have hm := (div_lt_iff₀ heps).mp hn
    nlinarith
  exact ⟨t,hk.trans ht,by simpa only [he t] using hd.trans hh⟩

