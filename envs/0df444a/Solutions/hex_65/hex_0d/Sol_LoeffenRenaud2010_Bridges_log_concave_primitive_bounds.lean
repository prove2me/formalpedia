-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.log_concave_primitive_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:39:45.113507+00:00
-- url     : https://prove2.me/submissions/bc015839-9b59-4c31-a8ef-428f54613131

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

open Set
set_option autoImplicit false

theorem solution (W I : ℝ → ℝ)
    (hC : ContinuousOn W (Ici 0)) (hIC : ContinuousOn I (Ici 0))
    (hW0 : 0 ≤ W 0) (hI0 : I 0 = 0)
    (hp : ∀ a > 0, 0 < W a)
    (hg : ∀ a > 0, 0 < deriv W a)
    (hW : ∀ x > 0, HasDerivAt W (deriv W x) x)
    (hI : ∀ x > 0, HasDerivAt I (W x) x)
    (hlog : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x))) :
    AntitoneOn (fun x => deriv W x / W x) (Ioi 0) ∧
      (∀ x > 0, 0 ≤ I x ∧ deriv W x * I x ≤ W x^2) := by
  let s : ℝ → ℝ := fun x => deriv W x / W x
  have H (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => Real.log (W x)) (s x) x :=
    (hW x hx).log (hp x hx).ne'
  have ha : AntitoneOn s (Ioi 0) := by
    refine (hlog.antitoneOn_deriv (fun x hx => (H x hx).differentiableAt)).congr ?_
    intro x hx
    exact (H x hx).deriv
  refine ⟨ha,?_⟩
  intro x hx
  have hii : Icc (0 : ℝ) x ⊆ Ici 0 := fun _ hz => hz.1
  have hnon : MonotoneOn I (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (hIC.mono hii) ?_ ?_
    · intro z hz
      rw [interior_Icc] at hz
      exact (hI z hz.1).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hI z hz.1).deriv]
      exact (hp z hz.1).le
  have hIn : 0 ≤ I x := by
    have H' := hnon (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx.le
    rwa [hI0] at H'
  refine ⟨hIn,?_⟩
  let f : ℝ → ℝ := fun z => W z - s x*I z
  have hb (z : ℝ) (hz : z ∈ interior (Icc 0 x)) : HasDerivAt f (deriv W z-s x*W z) z := by
    rw [interior_Icc] at hz
    exact (hW z hz.1).sub ((hI z hz.1).const_mul (s x))
  have hfm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ((hC.mono hii).sub ((hIC.mono hii).const_mul (s x)))
      (fun z hz => (hb z hz).differentiableAt.differentiableWithinAt)
    intro z hz
    change 0 ≤ deriv f z
    rw [(hb z hz).deriv,sub_nonneg]
    rw [interior_Icc] at hz
    exact (le_div_iff₀ (hp z hz.1)).1 (ha hz.1 hx hz.2.le)
  have hFx := hfm (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx.le
  have hFx' : s x*I x ≤ W x := by dsimp [f] at hFx; rw [hI0,mul_zero,sub_zero] at hFx; linarith
  calc
    deriv W x * I x = (s x*I x)*W x := by dsimp [s]; field_simp [(hp x hx).ne']
    _ ≤ W x ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hFx' (hp x hx).le
