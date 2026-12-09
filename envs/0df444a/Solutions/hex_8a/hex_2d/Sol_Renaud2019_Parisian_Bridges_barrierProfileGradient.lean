-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.barrierProfileGradient
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:57:11.559398+00:00
-- url     : https://prove2.me/submissions/ba180703-6854-434b-9fad-2523df22ce56

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hgb : 0 < parisianDeriv L p q W b)
    (hmin : ∀ t ≥ 0, parisianDeriv L p q W b ≤ parisianDeriv L p q W t)
    (hZ : ∀ t > 0, HasDerivAt (parisianScale L p q W) (parisianDeriv L p q W t) t)
    (x : ℝ) (hx : 0 < x) : 1 ≤ deriv (barrierProfile L p q W b) x := by
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let f := barrierProfile L p q W b
  let h : ℝ → ℝ := fun y => y-b+Z b/g b
  have ha (t : ℝ) : HasDerivAt h 1 t :=
    ((hasDerivAt_id t).sub_const b).add_const (Z b/g b)
  have hc : f b = h b := by simp [f, h, barrierProfile, Z, g]
  rcases lt_trichotomy x b with hxb | hxb | hbx
  · have he : f =ᶠ[𝓝 x] fun y => Z y / g b := by
      filter_upwards [Iio_mem_nhds hxb] with y hy
      exact if_pos (le_of_lt hy)
    have hdf : HasDerivAt f (g x/g b) x :=
      ((hZ x hx).div_const _).congr_of_eventuallyEq he
    rw [show deriv f x = g x/g b from hdf.deriv, le_div_iff₀ hgb, one_mul]
    exact hmin x hx.le
  · subst x
    have hleft : HasDerivWithinAt f 1 (Iic b) b := by
      have hh := (hZ b hx).div_const (g b)
      have hd : HasDerivAt (fun y => Z y / g b) 1 b := by
        simpa [Z, g, ne_of_gt hgb] using hh
      exact hd.hasDerivWithinAt.congr (fun _ hy => if_pos hy) (if_pos le_rfl)
    have hright : HasDerivWithinAt f 1 (Ici b) b := by
      apply (ha b).hasDerivWithinAt.congr _ hc
      intro y hy
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hby
      · exact hc
      · exact if_neg (not_le.mpr hby)
    have hdf : HasDerivAt f 1 b := by
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    rw [show deriv f b = 1 from hdf.deriv]
  · have he : f =ᶠ[𝓝 x] h := by
      filter_upwards [Ioi_mem_nhds hbx] with y hy
      exact if_neg (not_le.mpr hy)
    rw [show deriv f x = 1 from ((ha x).congr_of_eventuallyEq he).deriv]
