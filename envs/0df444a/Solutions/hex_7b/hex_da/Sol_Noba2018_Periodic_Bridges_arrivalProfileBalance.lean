-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.arrivalProfileBalance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:44:52.449516+00:00
-- url     : https://prove2.me/submissions/ef12b5bf-af96-4cf1-9b0d-0e681771747c

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Theorems.hex_52.hex_de.Thm_Noba2018_Periodic_Bridges_arrivalFiniteConvolution
import Theorems.hex_6b.hex_65.Thm_Noba2018_Periodic_Bridges_arrivalCoefficientNormalizes
import Theorems.hex_90.hex_1f.Thm_Noba2018_Periodic_Bridges_arrivalCappedScaleMoment
import Theorems.hex_a5.hex_fc.Thm_Noba2018_Periodic_Bridges_arrivalLinearDiscountTail
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r)
    (W V : ℝ → ℝ) (hVneg : ∀ s < 0, V s = 0)
    (hW : ContinuousOn W (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (hConv : ∀ x : ℝ, V x-W x = r*Noba2018.Periodic.convolution W V 0 x)
    (b x : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hθ : 0 < phi L (q+r)) (hg : 0 < g L q r W b)
    (hExp : IntegrableOn (fun y : ℝ => Real.exp (-(phi L (q+r))*y)*W y) (Ioi 0))
    (hLap : (∫ y in Ioi (0:ℝ), Real.exp (-(phi L (q+r))*y)*W y) = r⁻¹)
    (hTail : Ztilt L q r W b =
      r*(∫ y in Ioi (0:ℝ), Real.exp (-(phi L (q+r))*y)*W (b+y))) :
    let θ := phi L (q+r)
    let A := r/(θ*g L q r W b)
    let f := fun y : ℝ => A*W (min b y)+max 0 (y-b)
    let d := fun y : ℝ => Real.exp (-θ*y)*V x - V (x-y)
    IntegrableOn (fun y => d y*f y) (Ici 0) ∧
      r*(∫ y in Ici (0:ℝ), d y*f y) = profile L q r W V b x := by
  let θ := phi L (q+r)
  let A := r/(θ*g L q r W b)
  let f := fun y : ℝ => A*W (min b y)+max 0 (y-b)
  let d := fun y : ℝ => Real.exp (-θ*y)*V x - V (x-y)
  change IntegrableOn (fun y => d y*f y) (Ici 0) ∧
    r*(∫ y in Ici (0:ℝ), d y*f y) = profile L q r W V b x
  have hr₀ := hr.ne'
  have hCap := Noba2018.Periodic.Bridges.arrivalCappedScaleMoment W θ b hθ hb hExp
  have hCash := Noba2018.Periodic.Bridges.arrivalLinearDiscountTail θ b hθ hb
  have hE : IntegrableOn (fun y => Real.exp (-θ*y)*f y) (Ioi 0) := by
    have HD : IntegrableOn (fun y : ℝ => A*(Real.exp (-θ*y)*W (min b y)) +
        Real.exp (-θ*y)*max 0 (y-b)) (Ioi 0) := (hCap.1.const_mul A).add hCash.1
    refine HD.congr_fun ?_ measurableSet_Ioi
    intro y _
    dsimp [f]
    ring
  have hSub : (∫ y in Ioi b, Real.exp (-θ*y)*W y) =
      Real.exp (-θ*b)*Ztilt L q r W b/r := by
    let m (y : ℝ) := y+b
    have e : MeasurableEmbedding m := (Homeomorph.addRight b).isClosedEmbedding.measurableEmbedding
    have hp : MeasurePreserving m volume volume := measurePreserving_add_right volume b
    have hm : m ⁻¹' Ioi b = Ioi 0 := by ext y; simp [m]
    have h₁ : ∫ y in Ioi (0:ℝ), Real.exp (-θ*(y+b))*W (y+b) =
        ∫ y in Ioi b, Real.exp (-θ*y)*W y := by
      change ∫ y in Ioi (0:ℝ), (fun z => Real.exp (-θ*z)*W z) (m y) = _
      rw [← hm,← e.setIntegral_map (fun z : ℝ => Real.exp (-θ*z)*W z) (Ioi b),hp.map_eq]
    rw [← h₁, hTail, mul_div_assoc, mul_div_cancel_left₀ _ hr₀,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    change Real.exp (-θ*(y+b))*W (y+b) = Real.exp (-θ*b)*(Real.exp (-θ*y)*W (b+y))
    rw [add_comm y b, show -θ*(b+y) = -θ*b + -θ*y by ring,Real.exp_add]
    ring
  have hSp : (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*f y) =
      A*(∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*W (min b y)) +
      (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*max 0 (y-b)) := by
    rw [← integral_const_mul,← integral_add (hCap.1.const_mul A) hCash.1]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    dsimp [f]
    ring
  have hM : r*(∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*f y) = A := by
    rw [hSp,hCap.2,hCash.2,hLap,hSub]
    exact Noba2018.Periodic.Bridges.arrivalCoefficientNormalizes
      r θ b (Ztilt L q r W b) (W b) hr hθ hg
  have hI : IntervalIntegrable (fun y : ℝ => V (x-y)*f y) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    have hm : ContinuousOn (fun y => W (min b y)) (Icc 0 x) :=
      hW.comp (continuous_const.min continuous_id).continuousOn (fun y hy => le_min hb hy.1)
    have hF : ContinuousOn f (Icc 0 x) :=
      (continuousOn_const.mul hm).add
        (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
    exact (hV.comp (continuous_const.sub continuous_id).continuousOn
      (fun y hy => sub_nonneg.mpr hy.2)).mul hF
  have hEq : (Ioi (0:ℝ)).indicator (fun y => V (x-y)*f y) =
      (Ioc (0:ℝ) x).indicator (fun y => V (x-y)*f y) := by
    funext y
    by_cases h0 : 0 < y
    · by_cases h1 : y ≤ x
      · simp [Set.indicator,h0,h1]
      · simp [Set.indicator,h0,h1,hVneg _ (sub_neg.mpr (lt_of_not_ge h1))]
    · simp [Set.indicator,h0]
  have hF : IntegrableOn (fun y => V (x-y)*f y) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi,hEq,integrable_indicator_iff measurableSet_Ioc]
    exact hI.1
  have hEf : IntegrableOn (fun y => V x*(Real.exp (-θ*y)*f y)) (Ioi 0) := hE.const_mul (V x)
  have hB : IntegrableOn (fun y => d y*f y) (Ioi 0) := by
    refine (hEf.sub hF).congr_fun ?_ measurableSet_Ioi
    intro y _
    dsimp [d]
    ring
  have hR : volume.restrict (Ici (0:ℝ)) = volume.restrict (Ioi 0) := by
    apply Measure.restrict_congr_set
    filter_upwards [(show ∀ᵐ (y:ℝ) ∂volume, y ≠ 0 from ae_iff.mpr (by simp))] with y hy
    exact propext ⟨fun H => lt_of_le_of_ne H (Ne.symm hy), le_of_lt⟩
  rw [IntegrableOn,hR]
  refine ⟨hB,?_⟩
  have hS : (∫ y in Ioi (0:ℝ), d y*f y) =
      V x*(∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*f y) -
      ∫ y in (0:ℝ)..x, V (x-y)*f y := by
    have hh : (∫ y in Ioi (0:ℝ), V (x-y)*f y) = ∫ y in (0:ℝ)..x, V (x-y)*f y := by
      rw [intervalIntegral.integral_of_le hx,← integral_indicator measurableSet_Ioi,hEq,
        integral_indicator measurableSet_Ioc]
    rw [← hh,← integral_const_mul,← integral_sub hEf hF]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    dsimp [d]
    ring
  have hSwap : (∫ y in (0:ℝ)..x, V (x-y)*W y) = Noba2018.Periodic.convolution W V 0 x := by
    rcases hx.eq_or_lt with h|h
    · simp [← h,Noba2018.Periodic.convolution]
    · rw [Noba2018.Periodic.convolution,if_neg (not_le_of_gt h),sub_zero]
      have HS := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
        (fun z => V z * W (x-z)) x
      simpa using HS
  have hw (p : ℝ → ℝ) (hp : ∀ y < 0, p y = 0) : ∀ t ≤ 0, Wbar p t = 0 := by
    intro t ht
    rw [Wbar, intervalIntegral.integral_of_ge ht]
    have hZ : (∫ y in Ioc t 0, p y) = (∫ y in Ioc t 0, (0:ℝ)) := by
      apply setIntegral_congr_ae measurableSet_Ioc
      filter_upwards [(show ∀ᵐ (y:ℝ) ∂volume, y ≠ 0 from ae_iff.mpr (by simp))] with y hy hy'
      exact hp y (lt_of_le_of_ne hy'.2 hy)
    rw [hZ,integral_zero,neg_zero]
  have h1 : r*(V x*(∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*f y)) = V x*A := by
    rw [mul_left_comm,hM]
  rw [hS,mul_sub,h1]
  by_cases h : x ≤ b
  · have H : (∫ y in (0:ℝ)..x, V (x-y)*f y) = A*Noba2018.Periodic.convolution W V 0 x := by
      rw [← hSwap,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx] at hy
      have hyb := hy.2.trans h
      simp only [f,min_eq_right hyb,max_eq_left (sub_nonpos.mpr hyb),add_zero]
      ring
    rw [H]
    have H' : r*Noba2018.Periodic.convolution W V 0 x = V x-W x := (hConv x).symm
    rw [mul_left_comm,H']
    simp only [profile,Noba2018.Periodic.convolution,if_pos h,mul_zero,add_zero,hw V hVneg _ (sub_nonpos.mpr h),
      sub_zero,Wdouble,hw (Wbar V) (fun y hy => hw V hVneg y hy.le) _ (sub_nonpos.mpr h)]
    dsimp [A,θ]
    ring
  · have hbx : b ≤ x := (lt_of_not_ge h).le
    have H := Noba2018.Periodic.Bridges.arrivalFiniteConvolution W V A b x hb hbx hW hV
    change (∫ y in (0:ℝ)..x, V (x-y)*f y) = _ at H
    rw [H,hSwap]
    have H' : r*Noba2018.Periodic.convolution W V 0 x = V x-W x := (hConv x).symm
    have HC : (∫ y in (0:ℝ)..(x-b), V y*W (x-y)) = Noba2018.Periodic.convolution W V b x := by
      simp [Noba2018.Periodic.convolution,h]
    rw [HC]
    change V x*A - r*(A*Noba2018.Periodic.convolution W V 0 x -
      A*Noba2018.Periodic.convolution W V b x+A*W b*Wbar V (x-b)+Wdouble V (x-b)) = _
    rw [mul_add,mul_add,mul_sub,mul_left_comm r A,H']
    unfold profile
    dsimp [A,θ]
    ring
