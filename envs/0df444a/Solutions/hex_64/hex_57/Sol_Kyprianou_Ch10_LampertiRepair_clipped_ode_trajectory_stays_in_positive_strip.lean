-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.clipped_ode_trajectory_stays_in_positive_strip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:58:47.557483+00:00
-- url     : https://prove2.me/submissions/a7617156-342b-45bf-b4d7-86034f968371

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem solution (F y : ℝ → ℝ) (x T l R A B : ℝ)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : 0 < l) (hx : 0 < x)
    (hlx : l < x * Real.exp (-(A*T))) (hRx : (1+x) * Real.exp (B*T) - 1 < R)
    (hy0 : y 0 = x)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t)
    (hV : ∀ z ∈ Ioo l R, -A*z ≤ F z ∧ F z ≤ B*(1+z)) :
    ∀ t ∈ Icc 0 T, y t ∈ Ioo l R := by
  let S := (Icc 0 T ∩ y ⁻¹' Iic l) ∪ (Icc 0 T ∩ y ⁻¹' Ici R)
  have hc : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have hS : IsCompact S := (hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc l).union
    (hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc R)
  have hl0 : l < x := by
    refine hlx.trans_le ?_
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hA hT))
    simpa using mul_le_mul_of_nonneg_left he hx.le
  have hR0 : x < R := by
    refine lt_of_le_of_lt ?_ hRx
    have H := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (mul_nonneg hB hT))
      (show 0 ≤ 1+x by linarith)
    linarith
  by_contra! h
  obtain ⟨t,ht,htx⟩ := h
  have htS : t ∈ S := by
    by_cases H : y t ≤ l
    · exact Or.inl ⟨ht,H⟩
    · exact Or.inr ⟨ht,le_of_not_gt (fun hR => htx ⟨lt_of_not_ge H,hR⟩)⟩
  obtain ⟨s,hs,hMin⟩ := hS.exists_isLeast ⟨t,htS⟩
  have hsI : s ∈ Icc 0 T := hs.elim And.left And.left
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hsI.1 (Ne.symm (fun he => ?_))
    subst s
    rcases hs with H | H
    · exact (hy0.symm ▸ hl0).not_ge H.2
    · exact (hy0.symm ▸ hR0).not_ge H.2
  have hStrip (r : ℝ) (hr : 0 ≤ r) (hrs : r < s) : y r ∈ Ioo l R := by
    have hn : r ∉ S := fun H => hrs.not_ge (hMin H)
    exact ⟨lt_of_not_ge (fun H => hn (Or.inl ⟨⟨hr,hrs.le.trans hsI.2⟩,H⟩)),
      lt_of_not_ge (fun H => hn (Or.inr ⟨⟨hr,hrs.le.trans hsI.2⟩,H⟩))⟩
  have hC : ContinuousOn y (Icc 0 s) := hc.mono (Icc_subset_Icc_right hsI.2)
  have hD (r : ℝ) (hr : r ∈ Ioo 0 s) : HasDerivAt y (F (y r)) r :=
    (hy r ⟨hr.1.le,hr.2.le.trans hsI.2⟩).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le hsI.2))
  let p (r : ℝ) := Real.exp (A*r) * y r
  have hp : MonotoneOn p (Icc 0 s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => Real.exp (A*r) * (A*y r+F (y r))) (convex_Icc 0 s)
    · exact (by fun_prop : Continuous (fun r : ℝ => Real.exp (A*r))).continuousOn.mul hC
    · intro r hr
      rw [interior_Icc] at hr
      have he := (((hasDerivAt_id r).const_mul A).exp.mul (hD r hr)).hasDerivWithinAt (s := Icc 0 s)
      have H : HasDerivWithinAt p (Real.exp (A*r) * (A*y r+F (y r))) (Icc 0 s) r :=
        he.congr_deriv (by simp only [id_eq,mul_one]; ring)
      exact H.mono interior_subset
    · intro r hr
      rw [interior_Icc] at hr
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(hV _ (hStrip r hr.1.le hr.2)).1])
  let q (r : ℝ) := Real.exp (-(B*r)) * (1+y r)
  have hq : AntitoneOn q (Icc 0 s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => Real.exp (-(B*r)) * (F (y r)-B*(1+y r))) (convex_Icc 0 s)
    · exact (by fun_prop : Continuous (fun r : ℝ => Real.exp (-(B*r)))).continuousOn.mul
        (continuousOn_const.add hC)
    · intro r hr
      rw [interior_Icc] at hr
      have he := ((((hasDerivAt_id r).const_mul B).neg.exp).mul ((hD r hr).const_add 1)).hasDerivWithinAt (s := Icc 0 s)
      have H : HasDerivWithinAt q (Real.exp (-(B*r)) * (F (y r)-B*(1+y r))) (Icc 0 s) r :=
        he.congr_deriv (by simp only [id_eq,mul_one,Pi.neg_apply]; ring)
      exact H.mono interior_subset
    · intro r hr
      rw [interior_Icc] at hr
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hV _ (hStrip r hr.1.le hr.2)).2)
  have h0s : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl,hs0.le⟩
  have hss : s ∈ Icc 0 s := ⟨hs0.le,le_rfl⟩
  have hLower : x * Real.exp (-(A*s)) ≤ y s := by
    have H := hp h0s hss hs0.le
    change Real.exp (A*0) * y 0 ≤ Real.exp (A*s) * y s at H
    simp only [mul_zero,Real.exp_zero,one_mul,hy0] at H
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using H)
  have hu : 1+y s ≤ (1+x)*Real.exp (B*s) := by
    have H := hq h0s hss hs0.le
    change Real.exp (-(B*s)) * (1+y s) ≤ Real.exp (-(B*0)) * (1+y 0) at H
    rw [mul_zero,neg_zero,Real.exp_zero,one_mul,hy0,Real.exp_neg, mul_comm, ← div_eq_mul_inv] at H
    exact (div_le_iff₀ (Real.exp_pos _)).mp H
  have hlS : l < y s :=
    hlx.trans_le ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsI.2 hA))) hx.le).trans hLower)
  have hRS : y s < R := by
    have H := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsI.2 hB))
      (show 0 ≤ 1+x by linarith)
    linarith
  exact hs.elim (fun H => hlS.not_ge H.2) (fun H => hRS.not_ge H.2)
