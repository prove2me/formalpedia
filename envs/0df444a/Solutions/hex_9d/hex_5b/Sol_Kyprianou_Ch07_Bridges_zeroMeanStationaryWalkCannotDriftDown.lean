-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.zeroMeanStationaryWalkCannotDriftDown
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:37:30.031869+00:00
-- url     : https://prove2.me/submissions/597046e0-e41e-408b-9cf6-b538b20fef88

import Theorems.hex_ce.hex_c8.Thm_Kyprianou_Ch07_Bridges_futureSupremumRecursion
import Theorems.hex_cf.hex_6f.Thm_Kyprianou_Ch07_Bridges_identDistribIntegrableDifferenceZero
import Theorems.hex_74.hex_01.Thm_Kyprianou_Ch07_Bridges_stationaryMarginalsCannotDiverge
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hm : ∀ n, Measurable (S n))
    (hShift : ∀ n, P.map (fun (w : Omega) (k : Nat) => S (n+k) w-S n w) =
      P.map (fun (w : Omega) (k : Nat) => S k w))
    (hi : ∀ n, Integrable (fun w => S (n+1) w-S n w) P)
    (hz : ∀ n, (∫ w, S (n+1) w-S n w ∂P)=0) :
    ¬ (∀ᵐ w ∂P, Tendsto (fun n : Nat => S n w) atTop atBot) := by
  intro hDrift
  let D (n : Nat) (w : Omega) := S (n+1) w-S n w
  let G (f : Nat → Real) := (⨆ k : Nat, ENNReal.ofReal (f k)).toReal
  let V (n : Nat) (w : Omega) (k : Nat) := S (n+k) w-S n w
  let M (n : Nat) (w : Omega) := G (V n w)
  have hG : Measurable G := by
    apply Measurable.ennreal_toReal
    exact Measurable.iSup fun k => (measurable_pi_apply k).ennreal_ofReal
  have hV (n : Nat) : Measurable (V n) :=
    measurable_pi_lambda _ fun k => (hm (n+k)).sub (hm n)
  have hM (n : Nat) : Measurable (M n) := hG.comp (hV n)
  have hLaw (n : Nat) : P.map (M n)=P.map (M 0) := by
    have hL (j : Nat) : P.map (M j) = (P.map (fun (w : Omega) (k : Nat) => S k w)).map G := by
      change P.map (G ∘ V j) = _
      rw [← Measure.map_map hG (hV j),hShift j]
    exact (hL n).trans (hL 0).symm
  have hn (n : Nat) (w : Omega) : 0≤M n w := ENNReal.toReal_nonneg
  have hRec : ∀ᵐ w ∂P, ∀ n, M n w=max 0 (D n w+M (n+1) w) := by
    filter_upwards [hDrift] with w hw
    intro n
    exact (Kyprianou.Ch07.Bridges.futureSupremumRecursion (fun k => S k w)
      (bddAbove_range_of_tendsto_atTop_atBot hw) n).2
  have hEq (n : Nat) : ∀ᵐ w ∂P, M n w-M (n+1) w=D n w := by
    have hI : Integrable (fun w => M n w-M (n+1) w) P := by
      apply (hi n).norm.mono' ((hM n).sub (hM (n+1))).aestronglyMeasurable
      filter_upwards [hRec] with w hw
      change ‖M n w-M (n+1) w‖≤‖D n w‖
      simp only [Real.norm_eq_abs,hw n]
      by_cases h : 0≤D n w+M (n+1) w
      · rw [max_eq_right h,add_sub_cancel_right]
      · rw [max_eq_left (le_of_not_ge h),zero_sub,abs_neg,abs_of_nonneg (hn (n+1) w)]
        exact (by linarith : M (n+1) w≤ -D n w).trans (neg_le_abs _)
    have hId : IdentDistrib (M n) (M (n+1)) P P :=
      ⟨(hM n).aemeasurable,(hM (n+1)).aemeasurable,(hLaw n).trans (hLaw (n+1)).symm⟩
    have hMean := Kyprianou.Ch07.Bridges.identDistribIntegrableDifferenceZero P
      (M n) (M (n+1)) hId
      (Eventually.of_forall (hn n)) (Eventually.of_forall (hn (n+1))) hI
    have hNon : 0≤ᵐ[P] (fun w => M n w-M (n+1) w-D n w) := by
      filter_upwards [hRec] with w hw
      change 0≤M n w-M (n+1) w-D n w
      rw [hw n]
      linarith [le_max_right 0 (D n w+M (n+1) w)]
    have hInt : (∫ w, M n w-M (n+1) w-D n w ∂P)=0 := by
      rw [integral_sub hI (hi n),hMean,hz n,sub_self]
    have hAE := (integral_eq_zero_iff_of_nonneg_ae hNon (hI.sub (hi n))).mp hInt
    filter_upwards [hAE] with w hw
    change M n w-M (n+1) w-D n w=0 at hw
    linarith
  rw [← ae_all_iff] at hEq
  apply Kyprianou.Ch07.Bridges.stationaryMarginalsCannotDiverge P M hM hLaw
  filter_upwards [hEq,hDrift] with w hw hd
  have hTel (n : Nat) : M n w+S n w=M 0 w+S 0 w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he := hw n
      dsimp [D] at he
      linarith
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_atBot.1 hd (M 0 w+S 0 w-b)] with n h
  linarith [hTel n]
