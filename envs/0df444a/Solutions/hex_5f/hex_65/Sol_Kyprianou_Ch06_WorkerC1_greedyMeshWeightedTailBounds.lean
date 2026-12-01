-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyMeshWeightedTailBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T22:07:48.554602+00:00
-- url     : https://prove2.me/submissions/35155935-5064-4ca5-8258-647567a9ed1b

import Theorems.hex_67.hex_66.Thm_Kyprianou_Ch06_WorkerC1_filteredGreedyDiscountTail
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Mathlib
import Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
import Theorems.hex_83.hex_d5.Thm_Kyprianou_Ch06_WorkerC1_stoppedDiscountWeightedIntegral
import Theorems.hex_e2.hex_71.Thm_Kyprianou_Ch06_WorkerC1_normalisedRenewalDiscountExpectation
import Theorems.hex_29.hex_d4.Thm_Kyprianou_Ch06_WorkerC1_greedyEpochsAreMaximumContacts
import Theorems.hex_de.hex_79.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshDiscountGeometricBound
import Theorems.hex_fb.hex_16.Thm_Kyprianou_Ch06_WorkerC1_discountedMeshMeasurableIntegrable
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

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
    (H : Nat → Nat → (NNReal → Real) → WithTop NNReal)
    (hHm : ∀ n i, Measurable (H n i))
    (hRawT : ∀ᵐ w ∂P, ∀ n i, H n i (fun t => X t w) = T n i w)
    (hRestart : ∀ (tau : Omega → WithTop NNReal), IsStopTime F tau →
        (∀ᵐ w ∂P, tau w ≠ ⊤ → (tau w).untopD 0 ∈ MaximumContactTimes X w) →
        ∀ᵐ w ∂P, tau w ≠ ⊤ →
          let Y := fun u => X ((tau w).untopD 0+u) w-X ((tau w).untopD 0) w
          let y := fun n i => tau w + H n i Y
          (∀ n, y n 0 = tau w) ∧
          ∀ n i, y n (i+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | y n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
              r ∈ MaximumContactTimes X w}))
    (hMean : ∀ n, (∫ w, (c n : Real) * ∑' i,
      (if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) ∂P) = 1)
    (n : Nat) (tau : Omega → WithTop NNReal) (hTau : IsStopTime F tau)
    (hContact : ∀ᵐ w ∂P, tau w ≠ ⊤ → (tau w).untopD 0 ∈ MaximumContactTimes X w)
    (E : Set Omega) (hEm : MeasurableSet E)
    (hE : ∀ s : NNReal, MeasurableSet[F s] (E ∩ {w | tau w ≤ (s : WithTop NNReal)}))
    (p : Omega → WithTop NNReal → Prop) [∀ w, DecidablePred (p w)]
    (hp : ∀ w a b, a ≤ b → p w a → p w b)
    (hpm : ∀ i, MeasurableSet {w | p w (T n i w)})
    (hBracket : ∀ᵐ w ∂P,
      (∀ i, p w (T n i w) → tau w ≤ T n i w) ∧
      (∀ i, ¬p w (T n i w) → T n i w ≤ tau w) ∧
      (tau w ≠ ⊤ → ∃ i, p w (T n i w)))
    (u : WithTop NNReal → Real) (hum : Measurable u)
    (hub : ∀ s, 0 ≤ u s ∧ u s ≤ 1) :
    let f (s : WithTop NNReal) : Real :=
      if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))
    let B (w : Omega) : Real := (c n : Real) * ∑' i, if p w (T n i w) then f (T n i w) else 0
    (1-(c n : Real)) * (∫ w in E, u (tau w)*f (tau w) ∂P) ≤
      (∫ w in E, u (tau w)*B w ∂P) ∧
    (∫ w in E, u (tau w)*B w ∂P) ≤ ∫ w in E, u (tau w)*f (tau w) ∂P := by
  let f (s : WithTop NNReal) : Real :=
    if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))
  obtain ⟨hfm,hfa,hfb,hf0,hftop,hfmul⟩ := WorkerC1.extendedExponentialDiscountAlgebra
  let F' : Filtration NNReal (inferInstance : MeasurableSpace Omega) := ⟨F,hF.1.1,hF.1.2⟩
  let B (w : Omega) : Real := (c n : Real)*∑' i, if p w (T n i w) then f (T n i w) else 0
  let r (w : Omega) := (tau w).untopD 0
  let Y (w : Omega) (t : NNReal) := X (r w+t) w-X (r w) w
  let g (z : NNReal → Real) := (c n : Real)*∑' i, f (H n i z)
  have hg : Measurable g := measurable_const.mul (Measurable.tsum fun i => (show Measurable f from hfm).comp (hHm n i))
  have hG : (∫ w, g (fun t => X t w) ∂P) = 1 := by
    rw [← hMean n]; apply integral_congr_ae
    filter_upwards [hRawT] with w hw
    change (c n : Real) * ∑' i, f (H n i (fun t => X t w)) =
      (c n : Real) * ∑' i, f (T n i w)
    congr 1; apply tsum_congr; intro i; exact congrArg f (hw n i)
  have hTau' : IsStoppingTime F' tau := hTau
  have ht (w : Omega) (hw : tau w ≠ ⊤) : tau w = (r w : WithTop NNReal) := by
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hw
    change tau w = (((tau w).untopD 0 : NNReal) : WithTop NNReal); rw [← hv,WithTop.untopD_coe]
  let a (s : WithTop NNReal) := u s*f s
  have ham : Measurable a := hum.mul hfm
  have hatop : a ⊤ = 0 := by simp [a, f]
  have hW := WorkerC1.stoppedDiscountWeightedIntegral P F' X hX hIndependentOfPast tau hTau' r ht E hE hEm a g ham hg hatop
  change (∫ w in E, a (tau w)*g (Y w) ∂P) = (∫ w in E, a (tau w) ∂P) *
    (∫ w, g (fun t => X t w) ∂P) at hW
  rw [hG,mul_one] at hW
  have hstep (i : Nat) (w : Omega) : T n i w+(d n : WithTop NNReal) ≤ T n (i+1) w := by
    rw [hRec]; apply le_sInf; rintro _ ⟨q,hq,rfl⟩; exact hq.1.le
  have hDb (w : Omega) := WorkerC1.delayedMeshDiscountGeometricBound
    (fun i => T n i w) (d n) (hd n) (fun i => hstep i w)
  have hBbounds (w : Omega) :
      0 ≤ B w ∧ B w ≤ (c n : Real)*∑' i, (Real.exp (-(d n : Real)))^i := by
    let b (i : Nat) := if p w (T n i w) then f (T n i w) else 0
    have hbn (i : Nat) : 0 ≤ b i := by
      unfold b; split
      · exact (hfb (T n i w)).1
      · exact le_rfl
    have hbl (i : Nat) : b i ≤ (Real.exp (-(d n : Real)))^i := by
      unfold b; split; exact ((hDb w).1 i).2; positivity
    have hs := summable_geometric_of_lt_one (Real.exp_nonneg (-(d n : Real)))
      (Real.exp_lt_one_iff.mpr (by exact_mod_cast neg_lt_zero.mpr (hd n)))
    have hbs := Summable.of_nonneg_of_le hbn hbl hs
    exact ⟨mul_nonneg (c n).coe_nonneg (tsum_nonneg hbn),
      mul_le_mul_of_nonneg_left (hbs.tsum_le_tsum hbl hs) (c n).coe_nonneg⟩
  have hPath : ∀ᵐ w ∂P, 0 ≤ f (tau w)*g (Y w)-B w ∧
      f (tau w)*g (Y w)-B w ≤ (c n : Real)*f (tau w) := by
    filter_upwards [hRestart tau hTau hContact,hBracket] with w hw hb
    by_cases hf : tau w = ⊤
    · have hB0 : B w = 0 := by
        unfold B
        have he (i : Nat) : (if p w (T n i w) then f (T n i w) else 0) = 0 := by
          split
          · rename_i hp
            have htop : T n i w = ⊤ := top_le_iff.mp (hf ▸ hb.1 i hp)
            simp [f, htop]
          · rfl
        simp_rw [he]
        simp [B]
      simp [f, hf, hB0]
    · let x (i : Nat) := T n i w
      let y (i : Nat) := tau w+H n i (Y w)
      let R (s : WithTop NNReal) := sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | s+(d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})
      have hR : Monotone R := by
        intro a b hab; apply le_sInf; rintro _ ⟨r,hr,rfl⟩
        apply sInf_le; exact ⟨r,⟨(add_le_add_left hab _).trans_lt hr.1,hr.2⟩,rfl⟩
      have hy0 : y 0 = tau w := (hw hf).1 n
      have hx (i : Nat) : x (i+1) = R (x i) := hRec n i w
      have hy (i : Nat) : y (i+1) = R (y i) := (hw hf).2 n i
      have hys (i : Nat) : y i+(d n : WithTop NNReal) ≤ y (i+1) := by
        rw [hy]; apply le_sInf; rintro _ ⟨q,hq,rfl⟩; exact hq.1.le
      have hxm : Monotone x := monotone_nat_of_le_succ fun i =>
        (le_add_of_nonneg_right (zero_le : 0 ≤ (d n : WithTop NNReal))).trans (hstep i w)
      have hym : Monotone y := monotone_nat_of_le_succ fun i =>
        (le_add_of_nonneg_right (zero_le : 0 ≤ (d n : WithTop NNReal))).trans (hys i)
      have hsy : Summable (fun i => f (y i)) :=
        (WorkerC1.delayedMeshDiscountGeometricBound y (d n) (hd n) hys).2.1
      have hI := WorkerC1.filteredGreedyDiscountTail R hR x y hx hy hxm hym (p w) (hp w)
        (hb.2.2 hf) (fun i hi => hy0.symm ▸ hb.1 i hi) (fun i hi => hy0.symm ▸ hb.2.1 i hi)
        (by rw [hy0]; change T n 0 w ≤ _; rw [hT0]; exact zero_le)
        f hfa (fun t => (hfb t).1) (hDb w).2.1 hsy
      have hpos : 0 < f (tau w) := by
        change 0 < (if tau w = ⊤ then 0 else Real.exp (-(((tau w).untopD 0 : NNReal) : Real)))
        rw [if_neg hf]; positivity
      have hsH : Summable (fun i => f (H n i (Y w))) := by
        have hs := hsy.mul_left ((f (tau w))⁻¹)
        apply hs.congr
        intro i
        change (f (tau w))⁻¹*f (tau w+H n i (Y w)) = _
        have hmul : f (tau w + H n i (Y w)) = f (tau w) * f (H n i (Y w)) := hfmul _ _
        rw [hmul,← mul_assoc,inv_mul_cancel₀ (ne_of_gt hpos),one_mul]
      have heq : (∑' i, f (y i)) = f (tau w)*∑' i, f (H n i (Y w)) := by
        calc (∑' i, f (y i)) = ∑' i, (f (tau w) * f (H n i (Y w))) := by
               apply tsum_congr; intro i; change f (tau w + H n i (Y w)) = _; exact hfmul _ _
             _ = f (tau w) * ∑' i, f (H n i (Y w)) := hsH.tsum_mul_left _
      rw [heq,hy0] at hI
      change 0 ≤ f (tau w)*((c n : Real)*∑' i, f (H n i (Y w))) - B w ∧
        f (tau w)*((c n : Real)*∑' i, f (H n i (Y w))) - B w ≤ (c n : Real)*f (tau w)
      have h1 := mul_nonneg (c n).coe_nonneg hI.1
      have h2 := mul_le_mul_of_nonneg_left hI.2 (c n).coe_nonneg
      dsimp only [B]
      constructor <;> nlinarith only [h1,h2]
  have hτm : Measurable tau := hTau'.measurable.mono hTau'.measurableSpace_le le_rfl
  have hBm : Measurable B := measurable_const.mul (Measurable.tsum fun i =>
    Measurable.ite (hpm i) ((show Measurable f from hfm).comp
      ((show IsStoppingTime F' (T n i) from hStop n i).measurable.mono
        (show IsStoppingTime F' (T n i) from hStop n i).measurableSpace_le le_rfl)) measurable_const)
  have hBi : Integrable (fun w => u (tau w)*B w) P := by
    apply (integrable_const ((c n : Real)*∑' i, (Real.exp (-(d n : Real)))^i)).mono'
      ((hum.comp hτm).mul hBm).aestronglyMeasurable
    filter_upwards with w
    change |u (tau w) * B w| ≤ (c n : Real) * ∑' i, (Real.exp (-(d n : Real)))^i
    rw [abs_of_nonneg (mul_nonneg (hub (tau w)).1 (hBbounds w).1)]
    exact (mul_le_of_le_one_left (hBbounds w).1 (hub (tau w)).2).trans (hBbounds w).2
  have hAi : Integrable (fun w => a (tau w)) P := by
    apply (integrable_const (1:Real)).mono' (ham.comp hτm).aestronglyMeasurable
    filter_upwards with w
    change |u (tau w)*f (tau w)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (hub (tau w)).1 (hfb (tau w)).1)]
    exact (mul_le_of_le_one_left (hfb (tau w)).1 (hub (tau w)).2).trans (hfb (tau w)).2
  letI : P.IsComplete := ⟨fun A hA => hF.1.2 0 A (hComplete 0 A hA)⟩
  have hr : Measurable r := (WithTop.measurable_untopD 0).comp hτm
  have hev (g : Omega → NNReal) (hg : Measurable g) : Measurable (fun w => X (g w) w) :=
    (aemeasurable_iff_measurable (μ := P)).mp
      (Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation
        P X hX.1 (hX.2.2.2.2.mono fun w hw t => (hw t).1) g hg)
  have hYm : Measurable Y := measurable_pi_lambda _ fun t => (hev _ (hr.add measurable_const)).sub (hev _ hr)
  have hBounds : ∀ᵐ w ∂P,
      u (tau w)*B w ≤ a (tau w)*g (Y w) ∧
      a (tau w)*g (Y w) ≤ u (tau w)*B w+(c n : Real)*a (tau w) := by
    filter_upwards [hPath] with w hw
    have h1 := mul_nonneg (hub (tau w)).1 hw.1
    have h2 := mul_le_mul_of_nonneg_left hw.2 (hub (tau w)).1
    dsimp [a]
    constructor <;> nlinarith only [h1,h2]
  have hCi : Integrable (fun w => a (tau w)*g (Y w)) P := by
    apply (hBi.add (hAi.const_mul (c n : Real))).mono'
      ((ham.comp hτm).mul (hg.comp hYm)).aestronglyMeasurable
    filter_upwards [hBounds] with w hw
    have hnon : 0 ≤ a (tau w)*g (Y w) :=
      (mul_nonneg (hub (tau w)).1 (hBbounds w).1).trans hw.1
    change |a (tau w) * g (Y w)| ≤ _
    rw [abs_of_nonneg hnon]
    exact hw.2
  have hlo := integral_mono_ae (μ := P.restrict E) hBi.integrableOn hCi.integrableOn
    ((ae_restrict_of_ae (s := E) hBounds).mono fun w hw => hw.1)
  have hhi := integral_mono_ae (μ := P.restrict E) hCi.integrableOn (hBi.add (hAi.const_mul (c n : Real))).integrableOn
    ((ae_restrict_of_ae (s := E) hBounds).mono fun w hw => hw.2)
  rw [hW] at hlo hhi
  change (∫ w in E, a (tau w) ∂P) ≤
    ∫ w in E, (u (tau w) * B w + (c n : Real) * a (tau w)) ∂P at hhi
  rw [integral_add hBi.integrableOn (hAi.const_mul (c n : Real)).integrableOn,
    integral_const_mul] at hhi
  change (1-(c n : Real))*(∫ w in E, a (tau w) ∂P) ≤
    (∫ w in E, u (tau w)*B w ∂P) ∧
    (∫ w in E, u (tau w)*B w ∂P) ≤ ∫ w in E, a (tau w) ∂P
  exact ⟨by linarith,hlo⟩
