-- Prove2me | solution 1 for Kyprianou.Ch05.regularVariationRatioFromNormalised
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:56:27.899141+00:00
-- url     : https://prove2.me/submissions/eb8429bd-ed2d-4f9b-b6cd-bfae2fed2806

import Mathlib
open Filter
set_option autoImplicit false

/-- Divide the rescaled asymptotic by the original normalised asymptotic. -/
theorem solution (F L : Real → Real) (p D : Real) (l : Filter Real)
    (hD : 0 < D)
    (he : ∀ᶠ x in l, 0 < x)
    (hL : ∀ x : Real, 0 < x → 0 < L x)
    (hScale : ∀ a : Real, 0 < a → Tendsto (fun x => a*x) l l)
    (hSlow : ∀ a : Real, 0 < a → Tendsto (fun x => L (a*x)/L x) l (nhds 1))
    (h : Tendsto (fun x => F x/(x^p*L x/D)) l (nhds 1))
    (a : Real) (ha : 0 < a) :
    Tendsto (fun x => F (a*x)/F x) l (nhds (a^p)) := by
  have h₁ := (h.comp (hScale a ha)).div h (by norm_num : (1:Real) ≠ 0)
  have h₂ := (h₁.mul (hSlow a ha)).mul_const (a^p)
  simp only [div_self (by norm_num : (1:Real) ≠ 0),one_mul] at h₂
  have hpos : ∀ᶠ x in l, 0 < F x/(x^p*L x/D) :=
    h.eventually (Ioi_mem_nhds (by norm_num))
  apply h₂.congr'
  filter_upwards [he,hpos] with x hx hpx
  change F (a*x)/((a*x)^p*L (a*x)/D)/(F x/(x^p*L x/D)) *
    (L (a*x)/L x) * a^p = _
  rw [Real.mul_rpow ha.le hx.le]
  have hF : F x ≠ 0 := by
    intro hf
    rw [hf,zero_div] at hpx
    exact (lt_irrefl 0) hpx
  field_simp [hD.ne',hF,(hL x hx).ne',(hL (a*x) (mul_pos ha hx)).ne',
    (Real.rpow_pos_of_pos hx p).ne',(Real.rpow_pos_of_pos ha p).ne']
