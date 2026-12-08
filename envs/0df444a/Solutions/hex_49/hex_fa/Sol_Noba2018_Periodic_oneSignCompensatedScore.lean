-- Prove2me | solution 1 for Noba2018.Periodic.oneSignCompensatedScore
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:32:52.797931+00:00
-- url     : https://prove2.me/submissions/0a5f84f4-43cb-420d-a50b-b8bb33a2b16a

import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

private theorem exponentialPrimitive (c y : ℝ) (hc : c ≠ 0) :
    (∫ s in (0 : ℝ)..y, Real.exp (c*s)) = (Real.exp (c*y)-1)/c := by
  let F (s : ℝ) := Real.exp (c*s)/c
  have hh (s : ℝ) : HasDerivAt F (Real.exp (c*s)) s := by
    have H : HasDerivAt F (c*Real.exp (c*s)/c) s := by
      simpa only [F,id_eq,mul_one,mul_comm] using (((hasDerivAt_id s).const_mul c).exp).div_const c
    have hc' : c*Real.exp (c*s)/c = Real.exp (c*s) := by
      field_simp [hc]
    rw [hc'] at H
    exact H
  have hi : Continuous (fun s : ℝ => Real.exp (c*s)) := by fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0 : ℝ) y) => hh s) (hi.intervalIntegrable 0 y)
  rw [H]
  simp [F,sub_div]

open Filter Set
noncomputable section
set_option autoImplicit false

/-- A strictly increasing score that is negative at one positive point and
positive at a later point has one sign transition. Continuity at the cut is
not needed for the two exponential-integral sign bounds. -/
private theorem oneSignFromStrictMono (F : ℝ → ℝ)
    (hm : StrictMonoOn F (Ioi 0))
    (hleft : ∃ t > 0, F t < 0)
    (hright : ∃ t > 0, 0 < F t) :
    ∃ a > 0, (∀ t, 0 < t → t < a → F t < 0) ∧
      (∀ t, a < t → 0 < F t) := by
  let S : Set ℝ := {t | 0 < t ∧ F t ≤ 0}
  obtain ⟨l,hl,hfl⟩ := hleft
  obtain ⟨r,hr,hfr⟩ := hright
  have hS : S.Nonempty := ⟨l,hl,hfl.le⟩
  have hB : BddAbove S := by
    refine ⟨r,?_⟩
    intro t ht
    exact le_of_not_gt (fun h => (not_lt_of_ge ht.2) (hfr.trans (hm hr ht.1 h)))
  let a := sSup S
  have ha : 0 < a := hl.trans_le (le_csSup hB (show l ∈ S from ⟨hl,hfl.le⟩))
  refine ⟨a,ha,?_,?_⟩
  · intro t ht hta
    obtain ⟨u,hu,htu⟩ := exists_lt_of_lt_csSup hS hta
    exact (hm ht hu.1 htu).trans_le hu.2
  · intro t ht
    have ht0 : 0 < t := ha.trans ht
    exact lt_of_not_ge (fun h => (not_lt_of_ge (le_csSup hB (show t ∈ S from ⟨ht0,h⟩))) ht)

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- Subtract the endpoint slope inside the integral, not by differentiating
a singular boundary slope. The resulting score is strictly increasing on
positive frequencies and crosses zero exactly once in the sign sense. -/
theorem solution (D : ℝ → ℝ) (r w C b : ℝ) (hr : 0 < r) (hw : 0 ≤ w) (hC : 0 < C)
    (hb : 0 ≤ b) (hFit : b = 0 ∨ C = r*D b)
    (hD : IntervalIntegrable D volume 0 b)
    (hMon : ∀ u > 0, u ≤ b → D b ≤ D u) :
    let G (t : ℝ) := t+r*w+r*(∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u) -
      Real.exp (t*b)*C/t
    ∃ a > 0, (∀ t, 0 < t → t < a → G t ≤ 0) ∧ (∀ t, a < t → 0 ≤ G t) := by
  dsimp only
  let G (t : ℝ) := t+r*w+r*(∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u)-Real.exp (t*b)*C/t
  let E (u : ℝ) := D u-D b
  let F (t u : ℝ) := (t*Real.exp (u*t))*E u
  let S (t : ℝ) := t*G t
  have hE : IntervalIntegrable E volume 0 b := hD.sub intervalIntegrable_const
  have hF (t : ℝ) : IntervalIntegrable (F t) volume 0 b := by
    refine hE.continuousOn_mul ?_
    exact (by fun_prop : Continuous (fun u : ℝ => t*Real.exp (u*t))).continuousOn
  have hEp (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) b) : 0 ≤ E u := sub_nonneg.mpr (hMon u hu.1 hu.2.le)
  have hSp (t : ℝ) (ht : 0 < t) :
      S t = t^2+r*w*t-C+r*(∫ u in (0 : ℝ)..b,F t u) := by
    rcases hFit with hzero | hfit
    · simp [G,S,hzero] <;> field_simp [ht.ne'] <;> ring
    · let Q (u : ℝ) := Real.exp (u*t)
      have hQ : Continuous Q := by unfold Q; fun_prop
      have hQD : IntervalIntegrable (fun u => Q u*D u) volume 0 b :=
        hD.continuousOn_mul hQ.continuousOn
      have hQc : IntervalIntegrable (fun u => Q u*D b) volume 0 b :=
        (hQ.mul continuous_const).intervalIntegrable 0 b
      have hSplit : (∫ u in (0 : ℝ)..b,F t u) =
          t*((∫ u in (0 : ℝ)..b,Q u*D u)-(∫ u in (0 : ℝ)..b,Q u*D b)) := by
        have hFun : F t = fun u => t*(Q u*D u-Q u*D b) := by
          funext u
          dsimp [F,E,Q]
          ring
        rw [hFun,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hQD hQc]
      have hQv : (∫ u in (0 : ℝ)..b,Q u) = (Real.exp (t*b)-1)/t := by
        unfold Q
        simp_rw [mul_comm _ t]
        exact exponentialPrimitive t b ht.ne'
      rw [hSplit,intervalIntegral.integral_mul_const,hQv]
      unfold S G Q
      rw [hfit]
      field_simp [ht.ne'] <;> ring
  have hP (t : ℝ) (ht : 0 < t) : 0 ≤ ∫ u in (0 : ℝ)..b,F t u := by
    simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on_of_le_Ioo
      hb (intervalIntegrable_const (c := (0 : ℝ))) (hF t)
      (fun u hu => mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le) (hEp u hu))
  have hA : 0 ≤ ∫ u in (0 : ℝ)..b,E u := by
    simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on_of_le_Ioo
      hb (intervalIntegrable_const (c := (0 : ℝ))) hE hEp
  have hMono : StrictMonoOn S (Ioi 0) := by
    intro t ht u hu htu
    rw [hSp t ht,hSp u hu]
    have hL : (∫ y in (0 : ℝ)..b,F t y) ≤ ∫ y in (0 : ℝ)..b,F u y := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hb (hF t) (hF u) ?_
      intro y hy
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul htu.le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htu.le hy.1.le))
          (Real.exp_pos _).le hu.le) (hEp y hy)
    nlinarith [mul_pos (sub_pos.mpr htu) (add_pos ht hu),
      mul_nonneg (mul_nonneg hr.le hw) (sub_nonneg.mpr htu.le),
      mul_nonneg hr.le (sub_nonneg.mpr hL)]
  let A := ∫ u in (0 : ℝ)..b,E u
  let B := 1+r*w+r*Real.exp b*A
  have hB : 0 < B := by unfold B A; positivity
  let l := min 1 (C/(2*B))
  have hl : 0 < l := lt_min zero_lt_one (div_pos hC (mul_pos (by norm_num) hB))
  have hl1 : l ≤ 1 := min_le_left _ _
  have hlB : l*B ≤ C/2 := by
    have H := (le_div_iff₀ (mul_pos (by norm_num) hB)).mp (min_le_right 1 (C/(2*B)))
    linarith
  have hLB : (∫ u in (0 : ℝ)..b,F l u) ≤ l*Real.exp b*A := by
    unfold A
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hb (hF l) (hE.const_mul _) ?_
    intro u hu
    apply mul_le_mul_of_nonneg_right _ (hEp u hu)
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply Real.exp_le_exp.mpr
    exact (mul_le_of_le_one_right hu.1.le hl1).trans hu.2.le
  have hleft : S l < 0 := by
    rw [hSp l hl]
    have hh : l^2 ≤ l := by nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hl1)]
    have H := mul_le_mul_of_nonneg_left hLB hr.le
    dsimp [B] at hlB
    nlinarith
  have hright : 0 < S (C+1) := by
    have hR : 0 < C+1 := by linarith
    rw [hSp (C+1) hR]
    nlinarith [mul_nonneg (mul_nonneg hr.le hw) hR.le,mul_nonneg hr.le (hP (C+1) hR), sq_nonneg C]
  obtain ⟨a,ha,hl',hr'⟩ := oneSignFromStrictMono S hMono ⟨l,hl,hleft⟩ ⟨C+1,by linarith,hright⟩
  refine ⟨a,ha,?_,?_⟩
  · intro t ht hta
    exact nonpos_of_mul_nonpos_right (hl' t ht hta).le ht
  · intro t hat
    exact (pos_of_mul_pos_right (hr' t hat) (ha.trans hat).le).le

#print axioms solution
