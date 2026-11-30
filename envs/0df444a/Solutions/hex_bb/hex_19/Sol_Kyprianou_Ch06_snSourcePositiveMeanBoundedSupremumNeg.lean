-- Prove2me | solution 1 for Kyprianou.Ch06.snSourcePositiveMeanBoundedSupremumNeg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:00:30.413532+00:00
-- url     : https://prove2.me/submissions/4854cf02-b1d5-4ca4-85e1-d821cc687238

import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Theorems.hex_49.hex_41.Thm_Kyprianou_Ch06_snFiniteMeanLargeNegativeJumpIntegrable
import Theorems.hex_4b.hex_c1.Thm_Kyprianou_Ch06_snPositiveMeanInfimumLimit
import Theorems.hex_06.hex_b7.Thm_Kyprianou_Ch04_limitingDrawdown_positiveMeanClassification
import Theorems.hex_12.hex_57.Thm_Kyprianou_Ch04_nonpositiveSecantSlopeIff
import Theorems.hex_d8.hex_8a.Thm_Kyprianou_Ch03_exercise35LaplaceExponentRegularity
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology Pointwise
set_option autoImplicit false

/-- Transfer the positive-mean integrated-tail infimum limit to the Chapter 6 source law. -/
theorem solution {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (b mu : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧ (∫ w, X 1 w ∂P) = mu ∧ 0 < mu) :
    ∀ᵐ w ∂P, BddAbove (range (fun t : NNReal => -X t w)) := by
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => X t w
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hInt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Omega → E) (hf : AEStronglyMeasurable f P) :
      (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
    have hh := integral_map hId.aemeasurable
      (show AEStronglyMeasurable f (@Measure.map (NullMeasurableSpace Omega P) Omega
        inferInstance mOmega (fun w => w) P.completion) by rw [hmap]; exact hf)
    rw [hmap] at hh
    exact hh.symm
  have hmapf (f : Omega → ℝ) (hf : Measurable f) :
      P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
    have hfc : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
      fun _ hs => (hf hs).nullMeasurableSet
    ext A hA
    rw [Measure.map_apply hfc hA,Measure.map_apply hf hA]
    rfl
  have hY : IsRealLevyProcess P.completion Y := by
    refine ⟨fun t _ hs => (hX.1 t hs).nullMeasurableSet,
      hX.2.1,?_,hX.2.2.2.1,hX.2.2.2.2⟩
    intro s t
    exact (hmapf _ ((hX.1 (s+t)).sub (hX.1 s))).trans
      ((hX.2.2.1 s t).trans (hmapf _ (hX.1 t)).symm)
  have hT : IsLevyKhintchineTriplet P.completion Y b sigma2 nu := by
    refine ⟨hTriplet.1,hTriplet.2.1,hTriplet.2.2.1,?_⟩
    intro t theta
    change (∫ w : NullMeasurableSpace Omega P,
      Complex.exp (Complex.I*(↑(theta*X t w):ℂ)) ∂P.completion) = _
    have hm : Measurable (fun w : Omega => Complex.exp (Complex.I*(↑(theta*X t w):ℂ))) := by
      have h := hX.1 t
      fun_prop
    exact (hInt (fun w : Omega => Complex.exp (Complex.I*(↑(theta*X t w):ℂ)))
      hm.aestronglyMeasurable).trans (hTriplet.2.2.2 t theta)
  have hNeg : nu (Ici 0) = 0 := by
    rw [show Ici (0:ℝ) = Ioi 0 ∪ {0} by ext t; simp [le_iff_lt_or_eq,eq_comm]]
    apply le_antisymm _ (zero_le)
    exact (measure_union_le _ _).trans (by rw [hNoPositiveJumps,hTriplet.1,add_zero])
  obtain ⟨F,L,hEq,hb,hs,hnu⟩ :=
    Bridges.spectrallyNegativeSourceToAvram P.completion Y b sigma2 nu hY hT hNeg
  have hmY : Integrable (Y 1) P.completion := by
    have hh := (integrable_map_measure
      (show AEStronglyMeasurable (X 1) (@Measure.map (NullMeasurableSpace Omega P) Omega
        inferInstance mOmega (fun w => w) P.completion) by
          rw [hmap]; exact hMean.1.aestronglyMeasurable) hId.aemeasurable)
    apply hh.mp
    rw [hmap]
    exact hMean.1
  have hEq1 : L.X 1 =ᵐ[P.completion] Y 1 := hEq.mono fun w hw => hw 1
  have hML : Integrable (L.X 1) P.completion ∧
      (∫ w, L.X 1 w ∂P.completion) = mu ∧ 0 < mu := by
    refine ⟨hmY.congr hEq1.symm,?_,hMean.2.2⟩
    rw [integral_congr_ae hEq1]
    exact (hInt _ hMean.1.aestronglyMeasurable).trans hMean.2.1

  have hNot : ¬ (∀ᵐ w ∂P.completion, Antitone (fun t : NNReal => L.X t w)) := by
    intro h
    have he := (integral_nonpos_of_ae (show ∀ᵐ w ∂P.completion, L.X 1 w ≤ 0 by
      filter_upwards [h] with w hw
      have hz := hw (show (0:NNReal) ≤ 1 from zero_le)
      change L.X 1 w ≤ L.X 0 w at hz
      rw [L.X_zero] at hz
      exact hz) : (∫ w, L.X 1 w ∂P.completion) ≤ 0)
    linarith [hML.2.1,hML.2.2]
  obtain ⟨hzero,_,hconv,_,_⟩ :=
    Kyprianou.Ch03.exercise35LaplaceExponentRegularity P.completion F L
  have hslope := (snPositiveMeanInfimumLimit P.completion F L mu hML).1
  have hmean : ¬ (∀ epsilon : ℝ, 0 < epsilon → ∃ theta : ℝ,
      0 < theta ∧ L.ψ theta < epsilon * theta) := by
    intro h
    have hh := (Kyprianou.Ch04.nonpositiveSecantSlopeIff L.ψ hconv hzero).1 h
    rw [hslope,max_eq_right hMean.2.2.le] at hh
    linarith [hMean.2.2]
  have hB := Kyprianou.Ch04.limitingDrawdown_positiveMeanClassification
    P.completion F L hNot hmean
  have hB1 : P.completion {w | BddBelow (range (fun t : NNReal => L.X t w))} = 1 := by
    have hh := ENNReal.ofReal_toReal (measure_ne_top P.completion
      {w | BddBelow (range (fun t : NNReal => L.X t w))})
    rw [hB] at hh
    simpa using hh.symm
  have hsame : {w : NullMeasurableSpace Omega P | BddBelow (range (fun t : NNReal => L.X t w))}
      =ᵐ[P.completion] {w : NullMeasurableSpace Omega P | BddAbove (range (fun t : NNReal => -X t w))} := by
    filter_upwards [hEq] with w hw
    apply propext
    change BddBelow (range (fun t : NNReal => L.X t w)) ↔ BddAbove (range (fun t : NNReal => -X t w))
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨-a,?_⟩
      rintro _ ⟨t,rfl⟩
      have hh := ha (mem_range_self t)
      rw [hw t] at hh
      exact neg_le_neg hh
    · rintro ⟨a,ha⟩
      refine ⟨-a,?_⟩
      rintro _ ⟨t,rfl⟩
      change -a ≤ L.X t w
      rw [hw t]
      change -a ≤ X t w
      have hh := ha (mem_range_self t)
      linarith
  rw [measure_congr hsame] at hB1
  let E : Set Omega := ⋃ n : ℕ, ⋂ q : ℚ≥0, {w | -X (q:NNReal) w ≤ (n:ℝ)}
  have hE : MeasurableSet E := by
    apply MeasurableSet.iUnion
    intro n
    apply MeasurableSet.iInter
    intro q
    exact measurableSet_le (hX.1 _).neg measurable_const
  have he : {w | BddAbove (range (fun t : NNReal => -X t w))} =ᵐ[P] E := by
    filter_upwards [hX.2.2.2.2] with w hw
    apply propext
    change BddAbove (range (fun t : NNReal => -X t w)) ↔ w ∈ E
    simp only [E,mem_iUnion,mem_iInter,mem_setOf_eq]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨n,hn⟩ := exists_nat_gt a
      exact ⟨n,fun q => (ha (mem_range_self (q:NNReal))).trans hn.le⟩
    · rintro ⟨n,hn⟩
      refine ⟨(n:ℝ),?_⟩
      rintro _ ⟨t,rfl⟩
      by_contra! h
      obtain ⟨q,_,_,hqval⟩ :=
        AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
          (fun u : NNReal => -X u w-(n:ℝ)) t (t+1) (by simp) (sub_pos.mpr h)
          ((hw t).1.neg.sub continuousWithinAt_const)
      exact (not_lt_of_ge (hn q)) (sub_pos.mp hqval)
  have hB1' : P {w | BddAbove (range (fun t : NNReal => -X t w))} = 1 := hB1
  apply (ae_iff_measure_eq (hE.nullMeasurableSet.congr he.symm)).mpr
  simpa using hB1'
