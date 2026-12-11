-- Prove2me | solution 1 for Mata2024.Bridges.interiorCashValueAnalytic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:15.343471+00:00
-- url     : https://prove2.me/submissions/371c11e2-a2f8-4e13-a12b-c54d64360872

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d6.hex_0b.Thm_Mata2024_Bridges_startingReserveCashSqueezeFromUnitMoment
import Theorems.hex_06.hex_81.Thm_Mata2024_Bridges_startingReserveCashIntegralFromUnitMoment
import Theorems.hex_c7.hex_2b.Thm_Mata2024_Bridges_interiorExitDiscountContinuous
import Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q β b : ℝ) (hq : 0<q) (hβ : 0≤β) (hb : 0<b) :
    ContinuousOn (v M q β b) (Icc 0 b) ∧
      ∀ x∈Ioo 0 b,HasDerivAt (v M q β b) (phiUp M q b x+β*phiDown M q b x) x := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let A (x : ℝ) := v M q β b x
  let G (x : ℝ) := phiUp M q b x+β*phiDown M q b x
  have H (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hy : y≤b) :
      A y-A x=∫ z in x..y,G z := by
    obtain ⟨H₁,H₂⟩ := Mata2024.Bridges.startingReserveCashIntegralFromUnitMoment N hM.1 q b x y hq hb hx hxy hy
    obtain ⟨hU,hD⟩ := Noba2021.Bridges.exitPayoffsMonotone N q b hq.le
    have hu : IntervalIntegrable (phiUp M q b) volume x y := (hU.monotoneOn _).intervalIntegrable
    have hd : IntervalIntegrable (phiDown M q b) volume x y := (hD.antitoneOn _).intervalIntegrable
    unfold G
    rw [intervalIntegral.integral_add hu (hd.const_mul β),intervalIntegral.integral_const_mul]
    change VL M q y b-VL M q x b=∫ u in x..y,phiUp M q b u at H₁
    change VR M q x b-VR M q y b=∫ u in x..y,phiDown M q b u at H₂
    rw [← H₁,← H₂]
    unfold A v
    ring
  have hB (y : ℝ) : Noba2021.phiUp N q b y∈Icc 0 1 ∧ Noba2021.phiDown N q b y∈Icc 0 1 := by
    have hi := Noba2021.Bridges.exitPayoffIntegrable N q b y hq.le
    have h := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
    unfold Noba2021.phiUp Noba2021.phiDown
    refine ⟨⟨integral_nonneg (fun ω => ?_),?_⟩,⟨integral_nonneg (fun ω => ?_),?_⟩⟩
    · split <;> first | exact (h _).1 | exact le_rfl
    · simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using
        integral_mono hi.1 (integrable_const (1:ℝ)) (fun ω => by
          split <;> first | exact (h _).2 | norm_num)
    · split <;> first | exact (h _).1 | exact le_rfl
    · simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using
        integral_mono hi.2 (integrable_const (1:ℝ)) (fun ω => by
          split <;> first | exact (h _).2 | norm_num)
  have hLip₀ (x y : ℝ) (hx : x∈Icc 0 b) (hy : y∈Icc 0 b) (hxy : x≤y) :
      |A y-A x|≤(1+β)*(y-x) := by
    obtain ⟨hL,hR⟩ := Mata2024.Bridges.startingReserveCashSqueezeFromUnitMoment N hM.1 q b x y hq hb hx.1 hxy hy.2
    have hL₀ : 0≤VL M q y b-VL M q x b :=
      (mul_nonneg (sub_nonneg.mpr hxy) (hB x).1.1).trans hL.1
    have hR₀ : 0≤VR M q x b-VR M q y b :=
      (mul_nonneg (sub_nonneg.mpr hxy) (hB y).2.1).trans hR.1
    have hL₁ : VL M q y b-VL M q x b≤y-x := hL.2.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hB y).1.2 (sub_nonneg.mpr hxy))
    have hR₁ : VR M q x b-VR M q y b≤y-x := hR.2.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hB x).2.2 (sub_nonneg.mpr hxy))
    have he : A y-A x = (VL M q y b-VL M q x b)+β*(VR M q x b-VR M q y b) := by
      unfold A v; ring
    rw [he,abs_of_nonneg (add_nonneg hL₀ (mul_nonneg hβ hR₀))]
    calc
      _ ≤ (y-x)+β*(y-x) := add_le_add hL₁ (mul_le_mul_of_nonneg_left hR₁ hβ)
      _ = (1+β)*(y-x) := by ring
  have hLip : LipschitzOnWith ⟨1+β,by linarith⟩ A (Icc 0 b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rcases le_total x y with h|h
    · rw [Real.dist_eq,abs_sub_comm (A x),Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      exact hLip₀ x y hx hy h
    · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hLip₀ y x hy hx h
  refine ⟨hLip.continuousOn,?_⟩
  intro x hx
  obtain ⟨hu,hd⟩ := Mata2024.Bridges.interiorExitDiscountContinuous M hM q b x hq hx
  have hc : ContinuousAt G x := hu.add (continuousAt_const.mul hd)
  have hMono := Noba2021.Bridges.exitPayoffsMonotone N q b hq.le
  have hmG : Measurable G := hMono.1.measurable.add (hMono.2.measurable.const_mul β)
  have H₀ := (intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl (f:=G) (μ:=volume) (a:=x)) (hmG.stronglyMeasurable.stronglyMeasurableAtFilter) hc).const_add (A x)
  apply H₀.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rcases le_total x y with h|h
  · have H := H x y hx.1.le h hy.2.le
    linarith
  · have H := H y x hy.1.le h hx.2.le
    have E : (∫ z in y..x,G z) = -(∫ z in x..y,G z) := intervalIntegral.integral_symm x y
    rw [E] at H
    linarith
