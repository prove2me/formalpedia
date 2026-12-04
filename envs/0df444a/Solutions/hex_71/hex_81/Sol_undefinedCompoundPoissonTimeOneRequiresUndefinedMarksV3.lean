-- Prove2me | solution 1 for undefinedCompoundPoissonTimeOneRequiresUndefinedMarksV3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:06:20.14615+00:00
-- url     : https://prove2.me/submissions/e3f82589-8d4b-4690-bce2-e2a91a883778

import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Mathlib
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Theorems.hex_46.hex_c7.Thm_AvramDividend_Classical_avram_a06_compound_jumpCount_measurable_public
import Theorems.hex_5d.hex_29.Thm_levy_foundations_compoundPoissonJumpCountLaw
import Theorems.hex_20.hex_a9.Thm_ProbabilityTheory_poissonExpectation_hasSum
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
section counts
variable {Ω : Type} [MeasurableSpace Ω] {τ Y : ℕ → Ω → ℝ} {r : ℝ≥0} {ν' : Measure ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem driverInterarrivalMarkSequenceIndependentV3 (hd : IsCompoundPoissonDriver τ Y r ν' μ) :
    IndepFun (fun ω n => τ n ω) (fun ω n => Y n ω) μ := by
  classical
  have hmeas : ∀ i, Measurable (Sum.elim τ Y i) := by
    rintro (n | n)
    · exact hd.measurable_interarrival n
    · exact hd.measurable_mark n
  refine IndepFun.process_indepFun_process hd.measurable_interarrival hd.measurable_mark ?_
  intro I J
  set eL : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩ with heL
  set eR : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inr, Sum.inr_injective⟩ with heR
  have hdisj : Disjoint (I.map eL) (J.map eR) := by
    rw [Finset.disjoint_left]
    rintro x hxL hxR
    rw [Finset.mem_map] at hxL hxR
    obtain ⟨a, -, rfl⟩ := hxL
    obtain ⟨c, -, hc⟩ := hxR
    exact Sum.inr_ne_inl hc
  have key := hd.indep.indepFun_finset (I.map eL) (J.map eR) hdisj hmeas
  have φmeas : Measurable
      (fun (g : (I.map eL) → ℝ) (i : I) => g ⟨Sum.inl (i : ℕ), Finset.mem_map_of_mem eL i.2⟩) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have ψmeas : Measurable
      (fun (g : (J.map eR) → ℝ) (j : J) => g ⟨Sum.inr (j : ℕ), Finset.mem_map_of_mem eR j.2⟩) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact key.comp φmeas ψmeas


theorem driverJumpCountIndependentMarksAndExpectedCountV3
    (hd : IsCompoundPoissonDriver τ Y r ν' μ) (hr : 0 < r) (t : NNReal) :
    let N (ω : Ω) := jumpCount (fun n => arrival τ n ω) (t:ℝ)
    Measurable N ∧ IndepFun N (fun ω n => Y n ω) μ ∧
      (∫⁻ ω, (N ω : ENNReal) ∂μ) = (r:ENNReal) * t := by
  let N (ω : Ω) := jumpCount (fun n => arrival τ n ω) (t:ℝ)
  have hN : Measurable N := AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public τ hd.measurable_interarrival _
  have hφ : Measurable (fun g : ℕ → ℝ =>
      jumpCount (fun n => arrival (fun m ω' => ω' m) n g) (t : ℝ)) :=
    AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public (fun m (w : ℕ → ℝ) => w m) (fun m => measurable_pi_apply m) (t : ℝ)
  refine ⟨hN,(driverInterarrivalMarkSequenceIndependentV3 hd).comp hφ measurable_id,?_⟩
  change (∫⁻ ω, (N ω : ENNReal) ∂μ) = _
  have hdlf : LevyFoundations.IsCompoundPoissonDriver τ Y r ν' μ :=
    ⟨hd.measurable_interarrival,hd.measurable_mark,hd.indep,hd.law_interarrival,hd.law_mark⟩
  have hl : μ.map N = poissonMeasure (r*t) := levy_foundations_compoundPoissonJumpCountLaw hdlf hr t
  rw [← lintegral_map (f := fun n : Nat => (n:ENNReal)) (measurable_of_countable _) hN,hl]
  rw [lintegral_countable']
  let ν := poissonMeasure (r*t)
  have hs := poissonExpectation_hasSum (r*t)
  have he (n : ℕ) : (n:ENNReal) * ν {n} = ENNReal.ofReal ((n:ℝ)*ν.real {n}) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
      Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change (∑' n : ℕ, (n:ENNReal) * ν {n}) = _
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable,hs.tsum_eq]
  simp

end counts

theorem nonnegativeIndependentStoppedSumLintegralV2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Nat) (V : Nat → Ω → ENNReal)
    (hN : Measurable N) (hV : ∀ i, Measurable (V i))
    (hI : ∀ i, IndepFun N (V i) P)
    (hM : ∀ i, (∫⁻ w, V i w ∂P) = ∫⁻ w, V 0 w ∂P) :
    (∫⁻ w, ∑ i ∈ Finset.range (N w), V i w ∂ P) =
      (∫⁻ w, (N w : ENNReal) ∂ P) * ∫⁻ w, V 0 w ∂ P := by
  classical
  let A : Nat → Set Ω := fun i => {w | i < N w}
  have hA (i : Nat) : MeasurableSet (A i) := measurableSet_lt measurable_const hN
  let u (i : Nat) : Ω → ENNReal := (A i).indicator 1
  have hu (i : Nat) : Measurable (u i) := measurable_const.indicator (hA i)
  have he (w : Ω) : (∑ i ∈ Finset.range (N w), V i w) = ∑' i, u i w * V i w := by
    rw [tsum_eq_sum (s := Finset.range (N w))]
    · refine Finset.sum_congr rfl ?_
      intro i hi
      have hwi : w ∈ A i := Finset.mem_range.mp hi
      simp [u, indicator_of_mem hwi]
    · intro i hi
      have hwi : w ∉ A i := fun hh => hi (Finset.mem_range.mpr hh)
      simp [u, indicator_of_notMem hwi]
  have hen (w : Ω) : (N w : ENNReal) = ∑' i, u i w := by
    rw [tsum_eq_sum (s := Finset.range (N w))]
    · have eq : ∀ i ∈ Finset.range (N w), u i w = 1 := by
        intro i hi
        have hwi : w ∈ A i := Finset.mem_range.mp hi
        simp [u, indicator_of_mem hwi]
      rw [Finset.sum_congr rfl eq]
      simp
    · intro i hi
      have hwi : w ∉ A i := fun hh => hi (Finset.mem_range.mpr hh)
      simp [u, indicator_of_notMem hwi]
  simp_rw [he, hen]
  change (∫⁻ w, ∑' i, (u i * V i) w ∂P) = _
  rw [lintegral_tsum (fun i => ((hu i).mul (hV i)).aemeasurable),
      lintegral_tsum (fun i => (hu i).aemeasurable), ← ENNReal.tsum_mul_right]
  congr 1
  funext i
  have hf : Measurable (fun n : Nat => (Set.Ioi i).indicator (fun _ => (1:ENNReal)) n) :=
    measurable_const.indicator measurableSet_Ioi
  have hii : IndepFun (u i) (V i) P := (hI i).comp hf measurable_id
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hu i) (hV i) hii,hM]


theorem finiteCompoundPoissonSubadditiveMarkBoundV3
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ W : ℕ → Ω → ℝ) (r : NNReal) (hr : 0 < r) (F : Measure ℝ)
    (hd : IsCompoundPoissonDriver τ W r F P) (f : ℝ → ENNReal)
    (hm : Measurable f) (hz : f 0 = 0) (ha : ∀ x y, f (x+y) ≤ f x + f y) :
    (∫⁻ w, f (compoundPoisson 0 τ W 1 w) ∂P) ≤
      (r:ENNReal) * ∫⁻ y, f y ∂F := by
  let N (w : Ω) := jumpCount (fun i => arrival τ i w) 1
  obtain ⟨hN,hI,hE⟩ := driverJumpCountIndependentMarksAndExpectedCountV3 hd hr 1
  change (∫⁻ w, (N w : ENNReal) ∂P) = (r:ENNReal) * (1:NNReal) at hE
  let V (i : Nat) (w : Ω) := f (W i w)
  have hM (i : Nat) : (∫⁻ w, V i w ∂P) = ∫⁻ y, f y ∂F := by
    change (∫⁻ w, f (W i w) ∂P) = _
    rw [← lintegral_map hm (hd.measurable_mark i), (hd.law_mark i).map_eq]
  have hi (i : Nat) : IndepFun N (V i) P :=
    hI.comp measurable_id (hm.comp (measurable_pi_apply i))
  have hs (w : Ω) (n : Nat) : f (∑ i ∈ Finset.range n, W i w) ≤ ∑ i ∈ Finset.range n, V i w := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      exact (ha _ _).trans (add_le_add ih (le_rfl : f (W n w) ≤ V n w))
  calc
    _ ≤ (∫⁻ w, ∑ i ∈ Finset.range (N w), V i w ∂P) := by
      apply lintegral_mono
      intro w
      simpa only [compoundPoisson,piecewisePath,zero_mul,add_zero,zero_add,N] using hs w (N w)
    _ = _ := by
      rw [nonnegativeIndependentStoppedSumLintegralV2 P N V hN (fun i => hm.comp (hd.measurable_mark i))
        hi (fun i => (hM i).trans (hM 0).symm),hM,hE]
      simp

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ W : ℕ → Ω → ℝ) (r : NNReal) (hr : 0 < r) (F : Measure ℝ)
    (hd : IsCompoundPoissonDriver τ W r F P)
    (hp : (∫⁻ w, ENNReal.ofReal (compoundPoisson 0 τ W 1 w) ∂P) = ⊤)
    (hn : (∫⁻ w, ENNReal.ofReal (-compoundPoisson 0 τ W 1 w) ∂P) = ⊤) :
    Kyprianou.Ch07.HasUndefinedIIDMarkMean F := by
  have run (f : ℝ → ENNReal) (hm : Measurable f) (hz : f 0 = 0)
      (ha : ∀ x y, f (x+y) ≤ f x + f y)
      (hh : (∫⁻ w, f (compoundPoisson 0 τ W 1 w) ∂P) = ⊤) :
      (∫⁻ y, f y ∂F) = ⊤ := by
    by_contra he
    have hle := finiteCompoundPoissonSubadditiveMarkBoundV3 P τ W r hr F hd f hm hz ha
    rw [hh] at hle
    exact (not_le_of_gt (ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.mpr he))) hle
  refine ⟨run ENNReal.ofReal ENNReal.measurable_ofReal (by simp) (fun _ _ => ENNReal.ofReal_add_le) hp,?_⟩
  apply run (fun x => ENNReal.ofReal (-x)) (ENNReal.measurable_ofReal.comp measurable_neg) (by simp) _ hn
  intro x y
  simpa only [neg_add_rev,add_comm] using (show ENNReal.ofReal (-x + -y) ≤ ENNReal.ofReal (-x) + ENNReal.ofReal (-y) from ENNReal.ofReal_add_le)
