-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.continuousSignedCharacteristicRootsFromUniqueExtremaV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:05:37.002992+00:00
-- url     : https://prove2.me/submissions/d684ee19-39ec-4145-b2d2-acc140421b2d

import Theorems.hex_58.hex_99.Thm_Kyprianou_Ch06_Bridges_geometricGridSignedCharacteristicRootsV2
import Theorems.hex_48.hex_d6.Thm_Kyprianou_Ch06_Bridges_signedCharacteristicRootsClosedUnderWeakLimitsV2
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Theorems.hex_f3.hex_7e.Thm_Kyprianou_Ch06_Bridges_strictGridJointEpochHeightLimitV2
import Theorems.hex_4a.hex_be.Thm_Kyprianou_Ch06_Bridges_finiteWalkGridExtremaAttainedV2
import Theorems.hex_6f.hex_de.Thm_Kyprianou_Ch06_Bridges_epochHeightIndependenceOfAELimitsV2
import Theorems.hex_f0.hex_e5.Thm_Kyprianou_Ch02_identDistribPairOfAELimitsV1
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Signed convolution roots pass from the geometric grid to the actual completed extrema. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e g u : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (hgeom : ∀ᵐ w ∂P,
      0 < e w ∧ g w ≤ e w ∧
      BddAbove ((fun t => X t w) '' Icc 0 (e w)) ∧
      BddAbove ((fun t => -X t w) '' Icc 0 (e w)) ∧
      (∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t) ∧
      ContinuousWithinAt (fun r => X r w) (Iio (e w)) (e w) ∧
      (∀ r : NNReal, r ≤ e w →
        (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e w ∧
          |(v : Real)-(r : Real)| < eps ∧
          sSup ((fun t => X t w) '' Icc 0 (e w))-eps < X v w) → r = g w) ∧
      (∀ r : NNReal, r ≤ e w →
        (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e w ∧
          |(v : Real)-(r : Real)| < eps ∧
          sSup ((fun t => -X t w) '' Icc 0 (e w))-eps < -X v w) → r = u w)) :
    let high := fun w => sSup ((fun t => X t w) '' Icc 0 (e w))
    let low := fun w => -sSup ((fun t => -X t w) '' Icc 0 (e w))
    let pos := fun w => (g w,high w)
    let rev := fun w => (u w,low w)
    (∀ m : Nat, 0 < m → ∃ nu : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂P.map pos) =
      (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real)))^m) ∧
    (∀ m : Nat, 0 < m → ∃ nu : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂P.map rev) =
      (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real)))^m) := by
  dsimp only
  let d (n : Nat) : NNReal := 1 / ((n+1 : Nat) : NNReal)
  have hd (n : Nat) : 0 < d n := by dsimp [d]; positivity
  have hdl : Tendsto d atTop (𝓝 0) := by
    simpa [d] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
  let S (n k : Nat) := X ((k : NNReal)*d n)
  let N (n : Nat) (w : Omega) := Nat.ceil ((e w : Real)/(d n : Real))-1
  let H (n : Nat) (w : Omega) := sSup ((fun k : Nat => S n k w) '' {k | k ≤ N n w})
  let L (n : Nat) (w : Omega) := sInf ((fun k : Nat => S n k w) '' {k | k ≤ N n w})
  let G (n : Nat) (w : Omega) := sSup {k : Nat | k ≤ N n w ∧ S n k w = H n w}
  let D (n : Nat) (w : Omega) := sInf {k : Nat | k ≤ N n w ∧ S n k w = L n w}
  let U (n : Nat) (w : Omega) := ((G n w : NNReal)*d n,S n (G n w) w)
  let W (n : Nat) (w : Omega) := ((D n w : NNReal)*d n,S n (D n w) w)
  have hdisc (n : Nat) := Bridges.geometricGridSignedCharacteristicRootsV2
    P X hX e he p hp (d n) (hd n) hExp hind
  let high := fun w => sSup ((fun t => X t w) '' Icc 0 (e w))
  let low := fun w => -sSup ((fun t => -X t w) '' Icc 0 (e w))
  let pos := fun w => (g w,high w)
  let rev := fun w => (u w,low w)
  have hlim : ∀ᵐ w ∂P,
      Tendsto (fun n => U n w) atTop (𝓝 (pos w)) ∧
      Tendsto (fun n => W n w) atTop (𝓝 (rev w)) := by
    filter_upwards [hgeom] with w hw
    rcases hw with ⟨hpos,hge,hb,hbn,hr,hl,hu,hun⟩
    have hfin (n : Nat) : G n w ≤ N n w ∧ S n (G n w) w = H n w ∧
        D n w ≤ N n w ∧ S n (D n w) w = L n w ∧
        ∀ k ≤ N n w, S n k w ≤ H n w ∧ L n w ≤ S n k w :=
      Bridges.finiteWalkGridExtremaAttainedV2 (fun k => S n k w) (N n w)
    have hm (n k : Nat) (hk : k ≤ N n w) : S n k w ≤ S n (G n w) w := by
      rw [(hfin n).2.1]
      exact ((hfin n).2.2.2.2 k hk).1
    have hmn (n k : Nat) (hk : k ≤ N n w) : -S n k w ≤ -S n (D n w) w := by
      rw [(hfin n).2.2.2.1]
      exact neg_le_neg ((hfin n).2.2.2.2 k hk).2
    obtain ⟨hG,hN⟩ := Bridges.strictGridJointEpochHeightLimitV2
      (fun t => X t w) (e w) (g w) hpos d hd hdl
      (fun n => G n w) (fun n => (hfin n).1) hm hb hr hl hu
    obtain ⟨hD,_⟩ := Bridges.strictGridJointEpochHeightLimitV2
      (fun t => -X t w) (e w) (u w) hpos d hd hdl
      (fun n => D n w) (fun n => (hfin n).2.2.1) hmn hbn
      (fun t => (hr t).neg) hl.neg hun
    refine ⟨hG,?_⟩
    have hDt := continuous_fst.continuousAt.tendsto.comp hD
    have hDs : Tendsto (fun n => -S n (D n w) w) atTop
        (𝓝 (sSup ((fun t => -X t w) '' Icc 0 (e w)))) :=
      continuous_snd.continuousAt.tendsto.comp hD
    have hDs' : Tendsto (fun n => S n (D n w) w) atTop (𝓝 (low w)) := by
      simpa only [neg_neg] using hDs.neg
    exact hDt.prodMk_nhds hDs'
  have hU := hlim.mono fun _ h => h.1
  have hW := hlim.mono fun _ h => h.2
  have hUm (n : Nat) : AEMeasurable (U n) P := (hdisc n).1.aemeasurable
  have hWm (n : Nat) : AEMeasurable (W n) P := (hdisc n).2.1.aemeasurable
  have hposm := aemeasurable_of_tendsto_metrizable_ae' hUm hU
  have hrevm := aemeasurable_of_tendsto_metrizable_ae' hWm hW
  let A (n : Nat) : ProbabilityMeasure (NNReal × Real) :=
    ⟨P.map (U n), Measure.isProbabilityMeasure_map (hUm n)⟩
  let B (n : Nat) : ProbabilityMeasure (NNReal × Real) :=
    ⟨P.map (W n), Measure.isProbabilityMeasure_map (hWm n)⟩
  let a : ProbabilityMeasure (NNReal × Real) := ⟨P.map pos, Measure.isProbabilityMeasure_map hposm⟩
  let b : ProbabilityMeasure (NNReal × Real) := ⟨P.map rev, Measure.isProbabilityMeasure_map hrevm⟩
  have ha : Tendsto A atTop (𝓝 a) := (tendstoInDistribution_of_ae_tendsto hUm hposm hU).tendsto
  have hb : Tendsto B atTop (𝓝 b) := (tendstoInDistribution_of_ae_tendsto hWm hrevm hW).tendsto
  have hsign (n : Nat) : ∀ᵐ w ∂P, 0 ≤ (U n w).2 ∧ (W n w).2 ≤ 0 := by
    filter_upwards [hX.2.1] with w hz
    have hfin := Bridges.finiteWalkGridExtremaAttainedV2 (fun k => S n k w) (N n w)
    have hh := hfin.2.2.2.2 0 (Nat.zero_le _)
    have h0 : S n 0 w = 0 := by simpa [S] using hz
    rw [h0] at hh
    change 0 ≤ S n (G n w) w ∧ S n (D n w) w ≤ 0
    rw [hfin.2.1,hfin.2.2.2.1]
    exact hh
  have hsA (n : Nat) : ∀ᵐ z ∂(A n : Measure (NNReal × Real)), if true then 0 ≤ z.2 else z.2 ≤ 0 := by
    change ∀ᵐ z ∂P.map (U n), 0 ≤ z.2
    exact (ae_map_iff (hUm n) (measurableSet_le measurable_const measurable_snd)).mpr
      ((hsign n).mono fun _ h => h.1)
  have hsB (n : Nat) : ∀ᵐ z ∂(B n : Measure (NNReal × Real)), if false then 0 ≤ z.2 else z.2 ≤ 0 := by
    change ∀ᵐ z ∂P.map (W n), z.2 ≤ 0
    exact (ae_map_iff (hWm n) (measurableSet_le measurable_snd measurable_const)).mpr
      ((hsign n).mono fun _ h => h.2)
  have hmeas (v t : Real) :
      Measurable (fun z : NNReal × Real => Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex))) := by fun_prop
  constructor
  · intro m hm
    apply Bridges.signedCharacteristicRootsClosedUnderWeakLimitsV2 true m hm A a ha hsA
    intro n
    obtain ⟨nu,hroot⟩ := (hdisc n).2.2.1 m hm
    refine ⟨nu,?_⟩
    intro v t
    change (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂P.map (U n)) = _
    rw [integral_map (hUm n) (hmeas v t).aestronglyMeasurable]
    exact hroot v t
  · intro m hm
    apply Bridges.signedCharacteristicRootsClosedUnderWeakLimitsV2 false m hm B b hb hsB
    intro n
    obtain ⟨nu,hroot⟩ := (hdisc n).2.2.2 m hm
    refine ⟨nu,?_⟩
    intro v t
    change (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂P.map (W n)) = _
    rw [integral_map (hWm n) (hmeas v t).aestronglyMeasurable]
    exact hroot v t
