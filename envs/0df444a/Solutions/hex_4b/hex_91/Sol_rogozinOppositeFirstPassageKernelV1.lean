-- Prove2me | solution 1 for rogozinOppositeFirstPassageKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:23:36.142844+00:00
-- url     : https://prove2.me/submissions/fb5f62a0-1017-477d-ae38-8f241328afda

import Theorems.hex_7d.hex_a4.Thm_rogozinUpperOppositeMarkovKernelOfAllGoodPathsV1
import Theorems.hex_d9.hex_01.Thm_rogozinRealLevyEverywhereRightContinuousVersionV1
import Theorems.hex_02.hex_92.Thm_rogozinReflectingIntervalExchangesPassageAndOvershootLawsV1
import Theorems.hex_5f.hex_b3.Thm_rogozinOneSidedCDFForcesPhiNonnegV1
import Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)

    (alpha rho : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hExitLawMeasurability : ∀ x : Real,
      Measurable (fun omega =>
        x + X ((firstUpOfOne X x omega).untopD 0) omega - 1) ∧
      Measurable (fun omega =>
        -(x + X ((firstDownOfZero X x omega).untopD 0) omega)))
    (hOne :
    (∀ x y : Real, x ≤ 1 → 0 ≤ y →
       P {omega | let tau := firstUpOfOne X x omega
         tau ≠ ⊤ ∧
         x + X (tau.untopD 0) omega ≤ 1 + y} =
         (if x = 1 then (1 : ENNReal) else
           ENNReal.ofReal (rogozinPhi (alpha * rho) (y / (1 - x))))) ∧
     (∀ x y : Real, 0 ≤ x → 0 ≤ y →
       P {omega | let tau := firstDownOfZero X x omega
         tau ≠ ⊤ ∧
         -(x + X (tau.untopD 0) omega) ≤ y} =
         (if x = 0 then (1 : ENNReal) else
           ENNReal.ofReal (rogozinPhi (alpha * (1 - rho)) (y / x))))) :
    (∀ u : ℝ, 0 ≤ rogozinPhi (alpha * rho) u ∧ 0 ≤ rogozinPhi (alpha * (1-rho)) u) ∧
    ∀ x y : ℝ, 0 < x → x < 1 → 0 ≤ y →
      ((P {w | let T := firstUpOfOne X x w
      firstDownOfZero X x w < T ∧ T ≠ ⊤ ∧
      x + X (T.untopD 0) w ≤ 1+y}).toReal =
        ∫ z : ℝ in Ioi 0, rogozinPhi (alpha * rho) (y/(1+z)) ∂(lowerExitOvershootLaw P X x)) ∧
      ((P {w | let T := firstDownOfZero X x w
      firstUpOfOne X x w < T ∧ T ≠ ⊤ ∧
      -(x + X (T.untopD 0) w) ≤ y}).toReal =
        ∫ z : ℝ in Ioi 0, rogozinPhi (alpha * (1-rho)) (y/(1+z)) ∂(upperExitOvershootLaw P X x)) := by
  classical
  let p := alpha*rho
  let q := alpha*(1-rho)
  let P' := P.completion
  let : IsProbabilityMeasure P' := ⟨measure_univ (μ := P)⟩
  let π : NullMeasurableSpace Omega P → Omega := fun w => w
  have hπ : Measurable π := fun B hB => hB.nullMeasurableSet
  have hmπ : Measure.map π P' = P := by ext B hB; rw [Measure.map_apply hπ hB]; rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  have hX' := realLevyProcessPullsBackAlongMeasurePreservingV1 P P' π ⟨hπ,hmπ⟩ X hX
  obtain ⟨Y,hY,h0,hR,hYX⟩ := rogozinRealLevyEverywhereRightContinuousVersionV1 P' X' hX'
  let N := fun t w => -Y t w
  have hN := Kyprianou.Ch07.realLevyProcessNegation P' Y hY
  have hRN (w : NullMeasurableSpace Omega P) (r : NNReal) :
      ContinuousWithinAt (fun s => N s w) (Ici r) r := (hR w r).neg
  have hN0 (w : NullMeasurableSpace Omega P) : N 0 w = 0 := by simp [N,h0]
  have hClk (x : ℝ) : ∀ᵐ w ∂P',
      (∀ t, Y t w = X' t w) ∧ firstUpOfOne Y x w = firstUpOfOne X' x w ∧
        firstDownOfZero Y x w = firstDownOfZero X' x w := by
    filter_upwards [hYX] with w hw
    exact ⟨hw,by simp only [firstUpOfOne,hw],by simp only [firstDownOfZero,hw]⟩
  have hMeasY (x : ℝ) :
      Measurable (fun w => x+Y ((firstUpOfOne Y x w).untopD 0) w-1) ∧
      Measurable (fun w => -(x+Y ((firstDownOfZero Y x w).untopD 0) w)) := by
    constructor
    · apply (aemeasurable_iff_measurable (μ := P')).mp
      refine (((hExitLawMeasurability x).1.comp hπ).aemeasurable).congr ?_
      filter_upwards [hClk x] with w ⟨he,hu,hd⟩
      change x+X' ((firstUpOfOne X' x w).untopD 0) w-1 =
        x+Y ((firstUpOfOne Y x w).untopD 0) w-1
      rw [hu,he]
    · apply (aemeasurable_iff_measurable (μ := P')).mp
      refine (((hExitLawMeasurability x).2.comp hπ).aemeasurable).congr ?_
      filter_upwards [hClk x] with w ⟨he,hu,hd⟩
      change -(x+X' ((firstDownOfZero X' x w).untopD 0) w) =
        -(x+Y ((firstDownOfZero Y x w).untopD 0) w)
      rw [hd,he]
  have hUpY (x y : ℝ) (hx : x ≤ 1) (hy : 0 ≤ y) :
      P' {w | let tau := firstUpOfOne Y x w
        tau ≠ ⊤ ∧ x+Y (tau.untopD 0) w ≤ 1+y} =
        if x=1 then 1 else ENNReal.ofReal (rogozinPhi p (y/(1-x))) := by
    have h := hOne.1 x y hx hy
    change P' {w | let tau := firstUpOfOne X' x w
      tau ≠ ⊤ ∧ x+X' (tau.untopD 0) w ≤ 1+y} = _ at h
    rw [← h]
    apply measure_congr
    filter_upwards [hClk x] with w ⟨he,hu,_⟩
    apply propext
    change (firstUpOfOne Y x w ≠ ⊤ ∧ x+Y ((firstUpOfOne Y x w).untopD 0) w ≤ 1+y) ↔
      (firstUpOfOne X' x w ≠ ⊤ ∧ x+X' ((firstUpOfOne X' x w).untopD 0) w ≤ 1+y)
    simp only [hu,he]
  have hDownY (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      P' {w | let tau := firstDownOfZero Y x w
        tau ≠ ⊤ ∧ -(x+Y (tau.untopD 0) w) ≤ y} =
        if x=0 then 1 else ENNReal.ofReal (rogozinPhi q (y/x)) := by
    have h := hOne.2 x y hx hy
    change P' {w | let tau := firstDownOfZero X' x w
      tau ≠ ⊤ ∧ -(x+X' (tau.untopD 0) w) ≤ y} = _ at h
    rw [← h]
    apply measure_congr
    filter_upwards [hClk x] with w ⟨he,_,hd⟩
    apply propext
    change (firstDownOfZero Y x w ≠ ⊤ ∧ -(x+Y ((firstDownOfZero Y x w).untopD 0) w) ≤ y) ↔
      (firstDownOfZero X' x w ≠ ⊤ ∧ -(x+X' ((firstDownOfZero X' x w).untopD 0) w) ≤ y)
    simp only [hd,he]
  have hUpN (z y : ℝ) (hz : z ≤ 1) (hy : 0 ≤ y) :
      P' {w | let tau := firstUpOfOne N z w
        tau ≠ ⊤ ∧ z+N (tau.untopD 0) w ≤ 1+y} =
        if z=1 then 1 else ENNReal.ofReal (rogozinPhi q (y/(1-z))) := by
    let x := 1-z
    have hz' : 1-x = z := by unfold x; ring
    have h := hDownY x y (sub_nonneg.mpr hz) hy
    have hI : (x=0) ↔ z=1 := by unfold x; constructor <;> intro hh <;> linarith
    rw [if_congr hI rfl rfl] at h
    rw [← h]
    have hUp : firstUpOfOne N z = firstDownOfZero Y x := by
      rw [← hz']; exact (rogozinReflectingIntervalExchangesPassageAndOvershootLawsV1 P' Y x).1
    congr 1
    ext w
    simp only [mem_ofPred_eq,hUp]
    dsimp only [N,x]
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩
  have hDownN (z y : ℝ) (hz : 0 ≤ z) (hy : 0 ≤ y) :
      P' {w | let tau := firstDownOfZero N z w
        tau ≠ ⊤ ∧ -(z+N (tau.untopD 0) w) ≤ y} =
        if z=0 then 1 else ENNReal.ofReal (rogozinPhi p (y/z)) := by
    let x := 1-z
    have hz' : 1-x = z := by unfold x; ring
    have h := hUpY x y (by unfold x; linarith) hy
    have hI : (x=1) ↔ z=0 := by unfold x; constructor <;> intro hh <;> linarith
    rw [if_congr hI rfl rfl,hz'] at h
    rw [← h]
    have hDown : firstDownOfZero N z = firstUpOfOne Y x := by
      rw [← hz']; exact (rogozinReflectingIntervalExchangesPassageAndOvershootLawsV1 P' Y x).2.1
    congr 1
    ext w
    simp only [mem_ofPred_eq,hDown]
    dsimp only [N,x]
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩
  have hPhiP := rogozinOneSidedCDFForcesPhiNonnegV1 P' Y p hUpY
  have hPhiQ := rogozinOneSidedCDFForcesPhiNonnegV1 P' N q hUpN
  refine ⟨fun z => ⟨hPhiP z,hPhiQ z⟩,?_⟩
  intro x y hx hx1 hy
  have hLawU : upperExitOvershootLaw P' Y x = upperExitOvershootLaw P X x := by
    let Au (W : NNReal → NullMeasurableSpace Omega P → ℝ) :=
      {w | firstUpOfOne W x w < firstDownOfZero W x w}
    let Fu (W : NNReal → NullMeasurableSpace Omega P → ℝ) :=
      fun w => x+W ((firstUpOfOne W x w).untopD 0) w-1
    have hA : Au Y =ᵐ[P'] Au X' := by
      filter_upwards [hClk x] with w ⟨he,hu,hd⟩
      change (_ < _) = (_ < _)
      rw [hu,hd]
    have hF : Fu Y =ᵐ[P'.restrict (Au X')] Fu X' := by
      filter_upwards [ae_restrict_of_ae (hClk x)] with w ⟨he,hu,hd⟩
      simp only [Fu,hu,he]
    change (P'.restrict (Au Y)).map (Fu Y) = _
    rw [Measure.restrict_congr_set hA,Measure.map_congr hF]
    ext B hB
    have hm : Measurable (Fu X') := (hExitLawMeasurability x).1.comp hπ
    rw [Measure.map_apply hm hB,Measure.restrict_apply (hm hB)]
    unfold upperExitOvershootLaw
    rw [Measure.map_apply (hExitLawMeasurability x).1 hB,
      Measure.restrict_apply ((hExitLawMeasurability x).1 hB)]
    rfl
  have hLawD : lowerExitOvershootLaw P' Y x = lowerExitOvershootLaw P X x := by
    let Ad (W : NNReal → NullMeasurableSpace Omega P → ℝ) :=
      {w | firstDownOfZero W x w < firstUpOfOne W x w}
    let Fd (W : NNReal → NullMeasurableSpace Omega P → ℝ) :=
      fun w => -(x+W ((firstDownOfZero W x w).untopD 0) w)
    have hA : Ad Y =ᵐ[P'] Ad X' := by
      filter_upwards [hClk x] with w ⟨he,hu,hd⟩
      change (_ < _) = (_ < _)
      rw [hu,hd]
    have hF : Fd Y =ᵐ[P'.restrict (Ad X')] Fd X' := by
      filter_upwards [ae_restrict_of_ae (hClk x)] with w ⟨he,hu,hd⟩
      simp only [Fd,hd,he]
    change (P'.restrict (Ad Y)).map (Fd Y) = _
    rw [Measure.restrict_congr_set hA,Measure.map_congr hF]
    ext B hB
    have hm : Measurable (Fd X') := (hExitLawMeasurability x).2.comp hπ
    rw [Measure.map_apply hm hB,Measure.restrict_apply (hm hB)]
    unfold lowerExitOvershootLaw
    rw [Measure.map_apply (hExitLawMeasurability x).2 hB,
      Measure.restrict_apply ((hExitLawMeasurability x).2 hB)]
    rfl
  constructor
  · have h := rogozinUpperOppositeMarkovKernelOfAllGoodPathsV1 P' Y hY h0 hR p q hUpY hDownY hPhiP x y hx hx1 hy (hMeasY x).2
    rw [hLawD] at h
    rw [← h]
    apply congrArg ENNReal.toReal
    change P' {w | let T := firstUpOfOne X' x w
        firstDownOfZero X' x w < T ∧ T ≠ ⊤ ∧ x + X' (T.untopD 0) w ≤ 1+y} = _
    apply measure_congr
    filter_upwards [hClk x] with w ⟨he,hu,hd⟩
    apply propext
    change (firstDownOfZero X' x w < firstUpOfOne X' x w ∧ firstUpOfOne X' x w ≠ ⊤ ∧
      x+X' ((firstUpOfOne X' x w).untopD 0) w ≤ 1+y) ↔
      (firstDownOfZero Y x w < firstUpOfOne Y x w ∧
      firstUpOfOne Y x w ≠ ⊤ ∧ x+Y ((firstUpOfOne Y x w).untopD 0) w ≤ 1+y)
    simp only [hu,hd,he]
  · obtain ⟨hu,hd,_,hMeasure⟩ := rogozinReflectingIntervalExchangesPassageAndOvershootLawsV1 P' Y x
    have hMeasN : Measurable (fun w => -((1-x)+N ((firstDownOfZero N (1-x) w).untopD 0) w)) := by
      convert (hMeasY x).1 using 1
      funext w
      rw [hd]
      dsimp [N]
      ring
    have h := rogozinUpperOppositeMarkovKernelOfAllGoodPathsV1 P' N hN hN0 hRN q p hUpN hDownN hPhiQ
      (1-x) y (sub_pos.mpr hx1) (by linarith) hy hMeasN
    change firstUpOfOne N (1-x) = _ at hu
    change firstDownOfZero N (1-x) = _ at hd
    change lowerExitOvershootLaw P' N (1-x) = _ at hMeasure
    rw [hMeasure,hLawU] at h
    rw [← h]
    apply congrArg ENNReal.toReal
    change P' {w | let T := firstDownOfZero X' x w
      firstUpOfOne X' x w < T ∧ T ≠ ⊤ ∧ -(x+X' (T.untopD 0) w) ≤ y} = _
    apply measure_congr
    filter_upwards [hClk x] with w ⟨he,heu,hed⟩
    apply propext
    change (firstUpOfOne X' x w < firstDownOfZero X' x w ∧ firstDownOfZero X' x w ≠ ⊤ ∧
      -(x+X' ((firstDownOfZero X' x w).untopD 0) w) ≤ y) ↔
      (firstDownOfZero N (1-x) w < firstUpOfOne N (1-x) w ∧
      firstUpOfOne N (1-x) w ≠ ⊤ ∧ (1-x)+N ((firstUpOfOne N (1-x) w).untopD 0) w ≤ 1+y)
    rw [hu,hd,← heu,← hed]
    dsimp only [N]
    rw [← he]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,h2,by linarith⟩
