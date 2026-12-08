-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.log_convex_tail_add_exponential
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:11:34.483513+00:00
-- url     : https://prove2.me/submissions/37a8fa21-c85f-4428-9942-8611b89d7d90

import Theorems.hex_43.hex_a3.Thm_LoeffenRenaud2010_Bridges_log_convex_renewal_kernel
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (A t : ℝ) (hA : 0 ≤ A)
    (hf : LoeffenRenaud2010.LogConvex f) :
    LoeffenRenaud2010.LogConvex (fun x => f x+A*Real.exp (-t*x)) := by
  by_cases h : A = 0
  · simpa only [h,zero_mul,add_zero] using hf
  have hpA : 0 < A := lt_of_le_of_ne hA (Ne.symm h)
  let e : ℝ → ℝ := fun x => A*Real.exp (-t*x)
  have he (x : ℝ) : 0 < e x := mul_pos hpA (Real.exp_pos _)
  let a : ℝ → ℝ := fun x => Real.log A+(-t)*x
  have ha (x : ℝ) : Real.log (e x) = a x := by
    dsimp [e,a]
    rw [Real.log_mul hpA.ne' (Real.exp_pos _).ne',Real.log_exp]
  have Haff : ConvexOn ℝ (Ioi 0) a := by
    refine ⟨convex_Ioi _,?_⟩
    intro x hx y hy v w hv hw hvw
    simp only [a,smul_eq_mul]
    apply le_of_eq
    linear_combination -(Real.log A)*hvw
  have Haff' : ConvexOn ℝ (Ioi 0) (fun x => -a x) := by
    refine ⟨convex_Ioi _,?_⟩
    intro x hx y hy v w hv hw hvw
    simp only [a,smul_eq_mul]
    apply le_of_eq
    linear_combination (Real.log A)*hvw
  rcases hf with h0 | ⟨hp,hf⟩
  · exact Or.inr ⟨fun x hx => by change 0 < f x+e x; rw [h0 x hx,zero_add]; exact he x,
      Haff.congr (fun x hx => by change a x = Real.log (f x+e x); rw [h0 x hx,zero_add]; exact (ha x).symm)⟩
  let g : ℝ → ℝ := fun x => f x/e x
  have hg (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 < g x := div_pos (hp x hx) (he x)
  have hgc : ConvexOn ℝ (Ioi 0) (fun x => Real.log (g x)) := by
    apply (hf.add Haff').congr
    intro x hx
    dsimp [g]
    rw [Real.log_div (hp x hx).ne' (he x).ne',ha,sub_eq_add_neg]
  have hPlus := LoeffenRenaud2010.Bridges.log_convex_renewal_kernel g 1 1 zero_le_one zero_lt_one
    (Or.inr ⟨hg,hgc⟩)
  have hplus (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 < 1+g x := add_pos zero_lt_one (hg x hx)
  have hPlusC : ConvexOn ℝ (Ioi 0) (fun x => Real.log (1+g x)) := by
    rcases hPlus with hZ | ⟨_,hP⟩
    · exact False.elim ((hplus 1 (mem_Ioi.mpr zero_lt_one)).ne' (by simpa only [div_one] using hZ 1 zero_lt_one))
    · simpa only [div_one] using hP
  right
  refine ⟨fun x hx => add_pos (hp x hx) (he x),?_⟩
  apply (Haff.add hPlusC).congr
  intro x hx
  change a x+Real.log (1+g x) = Real.log (f x+e x)
  rw [← ha,← Real.log_mul (he x).ne' (hplus x hx).ne']
  congr 1
  dsimp [g]
  field_simp [(he x).ne'] <;> ring
