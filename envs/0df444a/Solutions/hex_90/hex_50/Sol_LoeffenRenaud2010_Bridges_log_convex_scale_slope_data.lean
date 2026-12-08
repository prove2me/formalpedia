-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.log_convex_scale_slope_data
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:38:48.011833+00:00
-- url     : https://prove2.me/submissions/25d4c621-651a-4fb9-be60-d8ab192284e4

import Theorems.hex_a2.hex_a1.Thm_LoeffenRenaud2010_Bridges_one_sided_derivative_nonnegative_interval
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

open Set
open scoped Topology
set_option autoImplicit false

theorem solution (W I : ℝ → ℝ)
    (hC : ContinuousOn W (Ioi 0)) (hIC : ContinuousOn I (Ioi 0))
    (hGC : ContinuousOn (deriv W) (Ioi 0))
    (hp : ∀ a > 0, 0 < W a) (hg : ∀ a > 0, 0 < deriv W a)
    (hW : ∀ x > 0, HasDerivAt W (deriv W x) x)
    (hI : ∀ x > 0, HasDerivAt I (W x) x)
    (hA : AntitoneOn (fun x => deriv W x / W x) (Ioi 0))
    (hlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (deriv W x))) :
    ∃ k : ℝ → ℝ, MonotoneOn k (Ioi 0) ∧
      (∀ x > 0, HasDerivWithinAt (deriv W) (k x*deriv W x) (Ioi x) x) ∧
      (∀ x > 0, 0 ≤ deriv W x-k x*W x) ∧
      (∀ x y : ℝ, 0 < x → x ≤ y →
        k x*(W y-W x) ≤ deriv W y-deriv W x ∧
        deriv W y-deriv W x ≤ k y*(W y-W x) ∧
        k y*(I y-I x) ≤ W y-W x) := by
  let g := deriv W
  let k := fun x => derivWithin (fun y => Real.log (g y)) (Ioi x) x
  have intEq : interior (Ioi (0 : ℝ)) = Ioi 0 := isOpen_Ioi.interior_eq
  have hk : MonotoneOn k (Ioi 0) := by
    simpa only [k,intEq] using hlog.monotoneOn_rightDeriv
  have hgd (x : ℝ) (hx : 0 < x) : HasDerivWithinAt g (k x*g x) (Ioi x) x := by
    have H := hlog.hasDerivWithinAt_rightDeriv_of_mem_interior (x := x) (by rwa [intEq])
    have H' := H.exp
    change HasDerivWithinAt (fun z => Real.exp (Real.log (g z)))
      (Real.exp (Real.log (g x))*k x) (Ioi x) x at H'
    rw [Real.exp_log (hg x hx),mul_comm] at H'
    apply H'.congr
    · exact fun y hy => (Real.exp_log (hg y (hx.trans hy))).symm
    · exact (Real.exp_log (hg x hx)).symm
  have hD (x : ℝ) (hx : 0 < x) : 0 ≤ g x-k x*W x := by
    have h' := (((hgd x hx).div (hW x hx).hasDerivWithinAt (hp x hx).ne')).neg
    have hM : MonotoneOn (fun z => -(g z/W z)) (Ioi x) :=
      fun a ha b hb hab => neg_le_neg (hA (hx.trans ha) (hx.trans hb) hab)
    have hnon := hM.derivWithin_nonneg (x := x)
    change 0 ≤ derivWithin (-(g / W)) (Ioi x) x at hnon
    rw [h'.derivWithin (uniqueDiffWithinAt_Ioi x)] at hnon
    have H : k x*g x*W x-g x*g x ≤ 0 := by
      have H := (div_le_iff₀ (sq_pos_of_pos (hp x hx))).1 (neg_nonneg.mp hnon)
      simpa only [zero_mul] using H
    rw [sub_nonneg]
    apply le_of_mul_le_mul_right _ (hg x hx)
    nlinarith
  refine ⟨k,hk,hgd,hD,?_⟩
  intro x y hx hxy
  have hy := hx.trans_le hxy
  have hsets : Icc x y ⊆ Ioi 0 := fun _ hz => hx.trans_le hz.1
  let lo : ℝ → ℝ := fun z => g z-k x*W z
  let hi : ℝ → ℝ := fun z => k y*W z-g z
  let tail : ℝ → ℝ := fun z => W z-k y*I z
  have a : lo x ≤ lo y := by
    apply LoeffenRenaud2010.Bridges.one_sided_derivative_nonnegative_interval lo x y hxy
      ((hGC.mono hsets).sub ((hC.mono hsets).const_mul (k x)))
    intro z hz
    have hz0 := hx.trans_le hz.1
    have hh := hk hx hz0 hz.1
    refine ⟨k z*g z-k x*g z,sub_nonneg.mpr (mul_le_mul_of_nonneg_right hh (hg z hz0).le),?_⟩
    exact (hgd z hz0).sub (((hW z hz0).const_mul (k x)).hasDerivWithinAt)
  have b : hi x ≤ hi y := by
    apply LoeffenRenaud2010.Bridges.one_sided_derivative_nonnegative_interval hi x y hxy
      (((hC.mono hsets).const_mul (k y)).sub (hGC.mono hsets))
    intro z hz
    have hz0 := hx.trans_le hz.1
    have hh := hk hz0 hy hz.2.le
    refine ⟨k y*g z-k z*g z,sub_nonneg.mpr (mul_le_mul_of_nonneg_right hh (hg z hz0).le),?_⟩
    exact (((hW z hz0).const_mul (k y)).hasDerivWithinAt).sub (hgd z hz0)
  have c : tail x ≤ tail y := by
    apply LoeffenRenaud2010.Bridges.one_sided_derivative_nonnegative_interval tail x y hxy
      ((hC.mono hsets).sub ((hIC.mono hsets).const_mul (k y)))
    intro z hz
    have hz0 := hx.trans_le hz.1
    have hh := ((le_div_iff₀ (hp y hy)).2 (sub_nonneg.mp (hD y hy))).trans (hA hz0 hy hz.2.le)
    refine ⟨g z-k y*W z,sub_nonneg.mpr ((le_div_iff₀ (hp z hz0)).1 hh),?_⟩
    exact ((hW z hz0).sub ((hI z hz0).const_mul (k y))).hasDerivWithinAt
  dsimp [lo,hi,tail] at a b c
  exact ⟨by linarith, by linarith, by linarith⟩
