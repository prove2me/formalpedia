-- Prove2me | solution 1 for Noba2018.Periodic.interventionFromSlopes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:50:56.13748+00:00
-- url     : https://prove2.me/submissions/8a1e3f5d-5aaa-4ae6-8958-2a5282b37d05

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ f t)
    (hl : ∀ t, 0 < t → t < b → 1 ≤ deriv f t)
    (hr : ∀ t > b, deriv f t ≤ 1) :
    ∀ x ≥ 0, Noba2018.Periodic.intervention f x =
      if x ≤ b then 0 else x-b+f b-f x := by
  let F : ℝ → ℝ := fun t => f t - t
  have hcF : ContinuousOn F (Ici 0) := hc.sub continuous_id.continuousOn
  have hdf (t : ℝ) (ht : 0 < t) : HasDerivAt F (deriv f t - 1) t :=
    (hd t ht).hasDerivAt.sub (hasDerivAt_id t)
  have hlo : MonotoneOn F (Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (hcF.mono fun _ hz => hz.1) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hdf t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hdf t ht.1).deriv]
      linarith [hl t ht.1 ht.2]
  have hhi : AntitoneOn F (Ici b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici b) (hcF.mono fun _ hz => hb.trans hz) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hdf t (hb.trans_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hdf t (hb.trans_lt ht)).deriv]
      linarith [hr t ht]
  intro x hx
  let y := min x b
  have hy0 : 0 ≤ y := le_min hx hb
  have hyx : y ≤ x := min_le_left x b
  have hyb : y ≤ b := min_le_right x b
  have hm (z : ℝ) (hz0 : 0 ≤ z) (hzx : z ≤ x) : F z ≤ F y := by
    by_cases hzb : z ≤ b
    · exact hlo ⟨hz0,hzb⟩ ⟨hy0,hyb⟩ (le_min hzx hzb)
    · have hbx : b ≤ x := (lt_of_not_ge hzb).le.trans hzx
      have hy : y = b := min_eq_right hbx
      rw [hy]
      exact hhi self_mem_Ici (show z ∈ Ici b from (lt_of_not_ge hzb).le) (lt_of_not_ge hzb).le
  have hG : IsGreatest {j : ℝ | ∃ l ∈ Icc (0 : ℝ) x, j = l+f (x-l)-f x}
      (x-y+f y-f x) := by
    constructor
    · refine ⟨x-y, ⟨sub_nonneg.mpr hyx, by linarith⟩, ?_⟩
      rw [sub_sub_cancel]
    · rintro j ⟨l, ⟨hl0, hlx⟩, rfl⟩
      have hh := hm (x-l) (sub_nonneg.mpr hlx) (by linarith)
      change f (x-l) - (x-l) ≤ f y - y at hh
      linarith
  unfold Noba2018.Periodic.intervention
  rw [hG.csSup_eq]
  by_cases hxb : x ≤ b
  · simp [y, min_eq_left hxb, hxb]
  · simp [y, min_eq_right (le_of_not_ge hxb), hxb]

