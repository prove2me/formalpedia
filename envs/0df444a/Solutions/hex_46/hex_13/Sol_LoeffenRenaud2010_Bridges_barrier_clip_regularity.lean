-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_clip_regularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:49:01.003149+00:00
-- url     : https://prove2.me/submissions/d1d86edb-99e3-4f83-b0e0-95b5da6fcca3

import Theorems.hex_e1.hex_99.Thm_LoeffenRenaud2010_Bridges_barrier_clip_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (hC : ContDiffOn ℝ 1 g (Ioi 0))
    (hL : LoeffenRenaud2010.LocallyLipschitzDerivative g) (htan : HasDerivAt g 1 b) :
    let v := fun t => if t ≤ b then g t else t-b+g b
    ContDiffOn ℝ 1 v (Ioi 0) ∧ LoeffenRenaud2010.LocallyLipschitzDerivative v := by
  let v := fun t => if t ≤ b then g t else t-b+g b
  have hD (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ g t :=
    ((hC.differentiableOn (by norm_num)) t ht).differentiableAt (Ioi_mem_nhds ht)
  obtain ⟨hl,hr⟩ := LoeffenRenaud2010.Bridges.barrier_clip_derivative g b htan (fun t ht _ => hD t ht)
  have he (t : ℝ) (ht : 0 < t) : deriv v t = if t ≤ b then deriv g t else 1 := by
    rcases lt_trichotomy t b with h|heq|h
    · simpa only [if_pos h.le] using (hl t ht h).deriv
    · subst t
      rw [if_pos le_rfl,(hr b le_rfl).deriv,htan.deriv]
    · simpa only [if_neg (not_le_of_gt h)] using (hr t h.le).deriv
  have hLip : LoeffenRenaud2010.LocallyLipschitzDerivative v := by
    intro a c ha hac
    obtain ⟨L,hL0,hLc⟩ := hL a c ha hac
    refine ⟨L,hL0,fun u hu w hw => ?_⟩
    rw [he u (ha.trans_le hu.1),he w (ha.trans_le hw.1)]
    by_cases hub : u ≤ b
    · rw [if_pos hub]
      by_cases hwb : w ≤ b
      · rw [if_pos hwb]
        exact hLc u hu w hw
      · rw [if_neg hwb,← htan.deriv]
        have hbc : b ∈ Icc a c := ⟨hu.1.trans hub,(lt_of_not_ge hwb).le.trans hw.2⟩
        have h := hLc u hu b hbc
        exact h.trans (mul_le_mul_of_nonneg_left (by
          rw [abs_of_nonpos (sub_nonpos.mpr hub),abs_of_nonpos (sub_nonpos.mpr (hub.trans (lt_of_not_ge hwb).le))]
          linarith [lt_of_not_ge hwb]) hL0)
    · rw [if_neg hub]
      by_cases hwb : w ≤ b
      · rw [if_pos hwb,← htan.deriv]
        have hbc : b ∈ Icc a c := ⟨hw.1.trans hwb,(lt_of_not_ge hub).le.trans hu.2⟩
        have h := hLc b hbc w hw
        exact h.trans (mul_le_mul_of_nonneg_left (by
          rw [abs_of_nonneg (sub_nonneg.mpr hwb),abs_of_nonneg (sub_nonneg.mpr (hwb.trans (lt_of_not_ge hub).le))]
          linarith [lt_of_not_ge hub]) hL0)
      · rw [if_neg hwb,sub_self,abs_zero]
        exact mul_nonneg hL0 (abs_nonneg _)
  have hc : ContinuousOn (deriv v) (Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := hx
    let a := x/2
    let c := x+1
    have ha : 0 < a := by dsimp [a]; positivity
    have ha' : a < x := by dsimp [a]; linarith
    have hc' : x < c := lt_add_one x
    obtain ⟨L,hL0,hL'⟩ := hLip a c ha (ha'.le.trans hc'.le)
    apply ContinuousAt.continuousWithinAt
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨min (min (x-a) (c-x)) (ε/(L+1)),lt_min (lt_min (sub_pos.mpr ha') (sub_pos.mpr hc'))
      (div_pos hε (by linarith)), ?_⟩
    intro t ht
    have hd := (show |t-x| < min (min (x-a) (c-x)) (ε/(L+1)) by simpa [Real.dist_eq] using ht)
    have hda := hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hdc := hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hde := hd.trans_le (min_le_right _ _)
    have HH := hL' t ⟨by linarith [(abs_lt.mp hda).1], by linarith [(abs_lt.mp hdc).2]⟩ x ⟨ha'.le,hc'.le⟩
    rw [Real.dist_eq]
    exact HH.trans_lt (by nlinarith [(lt_div_iff₀ (show 0 < L+1 by linarith)).mp hde,abs_nonneg (t-x)])
  refine ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi (0 : ℝ))).2 ⟨?_,?_⟩,hLip⟩
  · intro t ht
    by_cases hh : t < b
    · exact (hl t ht hh).differentiableAt.differentiableWithinAt
    · exact (hr t (le_of_not_gt hh)).differentiableAt.differentiableWithinAt
  · exact hc.congr (fun t ht => derivWithin_of_mem_nhds (Ioi_mem_nhds ht))
