-- Prove2me | solution 1 for EntrepChoice.TestChoice.V0_display
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:08.121185+00:00
-- url     : https://prove2.me/submissions/d49198ec-27e7-4e52-bdf0-85e3d7823e3a

import Mathlib
import Definitions.hex_fb.hex_d5.Def_EntrepChoice_TestChoice_Setting

open EntrepChoice.TestChoice

theorem solution (P : Params) (hP : Standing P) (T : Test) (hT : T.Valid) (hA : A1 P T) :
    testValue P T = P.p0 * P.e0 * (P.v - P.C)
      + (P.p0 * (1 - P.e0) * T.lv + (1 - P.p0) * P.e0 * (1 - T.ls))
        * (P.e0 * p1 P T .HB * P.v - P.C) - P.c := by
  have hp := hP.p0_pos.le
  have he := hP.e0_pos.le
  have hv := hP.v_pos.le
  have hp' := sub_nonneg.mpr hP.p0_lt_one.le
  have he' := sub_nonneg.mpr hP.e0_lt_one.le
  have hC : P.C = P.e0 * P.p0 * P.v := (sub_eq_zero.mp hP.V0_eq_zero).symm
  have hC0 : 0 ≤ P.C := hC ▸ mul_nonneg (mul_nonneg he hp) hv
  have hev : P.e0 * P.v ≤ P.v := mul_le_of_le_one_left hv hP.e0_lt_one.le
  have hCv : P.C ≤ P.v := by
    rw [hC]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right he hP.p0_lt_one.le) hv).trans hev
  have hHG : bestVal P T .HG = P.p0 * P.e0 * (P.v - P.C) := by
    simp only [bestVal, actVal, sumStates, joint, prior, sigProb, payoff,
      mul_one, mul_zero, zero_mul, add_zero]
    exact max_eq_left (max_le
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hev _) (mul_nonneg hp he))
      (mul_nonneg (mul_nonneg hp he) (sub_nonneg.mpr hCv)))
  -- Off HG, implementation cannot pay more than abandonment.
  have hoff (s : Sig) (hj : joint P T .high .good s = 0) (hm : 0 ≤ sigMass P T s) :
      bestVal P T s = max ((ideaMass P T s - P.p0 * sigMass P T s) * (P.e0 * P.v)) 0 := by
    have hi : actVal P T s .implement = -(sigMass P T s * P.C) := by
      simp only [actVal, sumStates, payoff, sigMass, hj]
      ring
    have hs : actVal P T s .switch =
        (ideaMass P T s - P.p0 * sigMass P T s) * (P.e0 * P.v) := by
      simp only [actVal, sumStates, payoff, ideaMass, sigMass, hC]
      ring
    have ha : actVal P T s .abandon = 0 := by simp [actVal, sumStates, payoff]
    rw [bestVal, hi, hs, ha]
    exact max_eq_right ((neg_nonpos.mpr (mul_nonneg hm hC0)).trans (le_max_right _ _))
  have hLG : bestVal P T .LG = 0 := by
    have hm : 0 ≤ sigMass P T .LG := by
      simp only [sigMass, sumStates, joint, prior, sigProb, mul_zero, zero_add, add_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg hp he') (sub_nonneg.mpr hT.lv_le_one))
        (mul_nonneg (mul_nonneg hp' he) hT.ls_nonneg)
    rw [hoff .LG (by simp [joint, sigProb]) hm]
    exact max_eq_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hA.lg_idea)
      (mul_nonneg he hv))
  have hLB : bestVal P T .LB = 0 := by
    have hm : 0 ≤ sigMass P T .LB := by
      simpa [sigMass, sumStates, joint, prior, sigProb] using mul_nonneg hp' he'
    have hi : ideaMass P T .LB = 0 := by simp [ideaMass, joint, sigProb]
    rw [hoff .LB (by simp [joint, sigProb]) hm, hi, zero_sub]
    exact max_eq_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hp hm))
      (mul_nonneg he hv))
  have hmass : sigMass P T .HB =
      P.p0 * (1 - P.e0) * T.lv + (1 - P.p0) * P.e0 * (1 - T.ls) := by
    simp [sigMass, sumStates, joint, prior, sigProb]
  have hm : 0 ≤ sigMass P T .HB := by
    rw [hmass]
    exact add_nonneg (mul_nonneg (mul_nonneg hp he') hT.lv_nonneg)
      (mul_nonneg (mul_nonneg hp' he) (sub_nonneg.mpr hT.ls_le_one))
  -- Keep the posterior identity valid even for a zero-probability signal.
  have hpost : sigMass P T .HB * p1 P T .HB = ideaMass P T .HB := by
    by_cases hz : sigMass P T .HB = 0
    · have hi : ideaMass P T .HB ≤ sigMass P T .HB := by
        rw [hmass]
        simp only [ideaMass, joint, prior, sigProb, mul_zero, zero_add]
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hp' he) (sub_nonneg.mpr hT.ls_le_one))
      rw [hz, zero_mul]
      simpa [hz] using le_antisymm hA.hb_idea (by simpa [hz] using hi)
    · rw [p1, ← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ hz]
  have hHB : bestVal P T .HB = sigMass P T .HB * (P.e0 * p1 P T .HB * P.v - P.C) := by
    rw [hoff .HB (by simp [joint, sigProb]) hm,
      max_eq_left (mul_nonneg (sub_nonneg.mpr hA.hb_idea) (mul_nonneg he hv)), ← hpost, hC]
    ring
  rw [testValue, hHG, hHB, hLG, hLB, add_zero, add_zero, hmass]
