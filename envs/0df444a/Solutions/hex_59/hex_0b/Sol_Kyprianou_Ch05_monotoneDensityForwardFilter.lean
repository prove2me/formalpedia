-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneDensityForwardFilter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:16.207193+00:00
-- url     : https://prove2.me/submissions/d533dea9-311e-4c0f-a77e-cf5103193f4f

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_86.hex_1b.Thm_Kyprianou_Ch05_monotoneDensityNormalisedSecants
import Theorems.hex_d1.hex_0c.Thm_Kyprianou_Ch05_monotoneDensityNormalisedBounds
import Theorems.hex_d9.hex_5a.Thm_Kyprianou_Ch05_monotoneDensitySecantLimit
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
theorem solution
    (U : Measure Real) (u L : Real → Real) (rho : Real) (l : Filter Real)
    (he : ∀ᶠ x in l, 0 < x)
    (hL : ∀ x : Real, 0 < x → 0 < L x)
    (hr : 0 < rho)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hLocallyFinite : ∀ a : Real, U (Icc 0 a) < ⊤)
    (hScale : ∀ a : Real, 0 < a → Tendsto (fun x => a*x) l l)
    (hSlow : ∀ a : Real, 0 < a → Tendsto (fun x => L (a*x)/L x) l (nhds 1))
    (hMono : ∀ a b : Real, 0 < a → a < 1 → 1 < b →
      ∀ᶠ x in l, MonotoneOn u (Icc (a*x) (b*x)) ∨ AntitoneOn u (Icc (a*x) (b*x)))
    (hCum : Tendsto (fun x => (cumulativePotential U x).toReal /
      (x^rho * L x / Real.Gamma (1+rho))) l (nhds 1)) :
    Tendsto (fun x => u x / (x^(rho-1)*L x/Real.Gamma rho)) l (nhds 1) := by
  let F : Real → Real := fun x => (cumulativePotential U x).toReal
  let C : Real → Real := fun x => x^rho*L x/Real.Gamma (1+rho)
  let A : Real → Real → Real := fun a x => (F x/C x - F (a*x)/C x)/(1-a)
  let B : Real → Real → Real := fun b x => (F (b*x)/C x - F x/C x)/(b-1)
  have hs := monotoneDensityNormalisedSecants F L rho l he hL hr hScale hSlow hCum
  have hb (a b : Real) (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) :
      ∀ᶠ x in l, min (A a x) (B b x) ≤ u x*x/C x ∧
        u x*x/C x ≤ max (A a x) (B b x) := by
    filter_upwards [he,hMono a b ha ha1 hb] with x hx hm
    exact monotoneDensityNormalisedBounds U u L rho a x b hx ha ha1 hb
      (hL x hx) hr hDensity hNonnegative hLocallyFinite hm
  have h := (monotoneDensitySecantLimit l (fun x => u x*x/C x) A B rho
    hs.1 hs.2 hb).div_const rho
  rw [div_self hr.ne'] at h
  apply h.congr'
  filter_upwards [he] with x hx
  change (u x*x/(x^rho*L x/Real.Gamma (1+rho)))/rho = _
  rw [add_comm 1 rho, Real.Gamma_add_one hr.ne', Real.rpow_sub hx]
  rw [Real.rpow_one]
  have hg := (Real.Gamma_pos_of_pos hr).ne'
  field_simp [hr.ne',hx.ne',(hL x hx).ne',hg,(Real.rpow_pos_of_pos hx rho).ne']
