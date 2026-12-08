-- Prove2me | solution 1 for Noba2018.Periodic.lemma4_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:22:48.704377+00:00
-- url     : https://prove2.me/submissions/22b767b0-1afa-44e8-bd5e-bb46a59970e9

import Theorems.hex_08.hex_0b.Thm_Noba2018_Periodic_Bridges_profileJetAway
import Mathlib.Tactic
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

private theorem profileDerivativesLocal (W V : ℝ → ℝ) (r d b : ℝ) (hb : 0 < b)
    (hV0 : ∀ t < 0, V t = 0) (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVs : ∀ t > 0, DifferentiableAt ℝ V t)
    (hWd : ∀ j : ℕ, j ≤ 2 → ∀ t > 0,
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t)
    (hWc : ∀ j : ℕ, j ≤ 3 → ContinuousOn (iteratedDeriv j W) (Ioi 0)) :
    let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
    ∀ x > 0, x ≠ b →
      deriv F x = r*(deriv W x+r*convolution (deriv W) V b x)/d-r*Wbar V (x-b) ∧
      iteratedDeriv 2 F x = r*(iteratedDeriv 2 W x+r*V (x-b)*deriv W b+
          r*convolution (iteratedDeriv 2 W) V b x)/d-r*V (x-b) ∧
      iteratedDeriv 3 F x = r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
          r*V (x-b)*iteratedDeriv 2 W b+r*convolution (iteratedDeriv 3 W) V b x)/d-r*deriv V (x-b) := by
  dsimp only
  let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
  let D := fun x => r*(deriv W x+r*convolution (deriv W) V b x)/d-r*Wbar V (x-b)
  let E := fun x => r*(iteratedDeriv 2 W x+r*V (x-b)*deriv W b+
    r*convolution (iteratedDeriv 2 W) V b x)/d-r*V (x-b)
  let G := fun x => r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
    r*V (x-b)*iteratedDeriv 2 W b+r*convolution (iteratedDeriv 3 W) V b x)/d-r*deriv V (x-b)
  have jet := Noba2018.Periodic.Bridges.profileJetAway W V r d b hb hV0 hVpos hVc hVmon hVs hWd hWc
  have hFD (x : ℝ) (hx0 : 0 < x) (hx : x ≠ b) : HasDerivAt F (D x) x := (jet x hx0 hx).1
  have hDE (x : ℝ) (hx0 : 0 < x) (hx : x ≠ b) : HasDerivAt D (E x) x := (jet x hx0 hx).2.1
  have hEG (x : ℝ) (hx0 : 0 < x) (hx : x ≠ b) : HasDerivAt E (G x) x := (jet x hx0 hx).2.2
  intro x hx0 hx
  change deriv F x = D x ∧ iteratedDeriv 2 F x = E x ∧ iteratedDeriv 3 F x = G x
  have hN (y : ℝ) (hy0 : 0 < y) (hy : y ≠ b) : ∀ᶠ z in 𝓝 y, 0 < z ∧ z ≠ b := by
    filter_upwards [Ioi_mem_nhds hy0, (isOpen_ne.mem_nhds hy : {z : ℝ | z ≠ b} ∈ 𝓝 y)] with z hz hz'
    exact ⟨hz,hz'⟩
  have hSecond (y : ℝ) (hy0 : 0 < y) (hy : y ≠ b) : iteratedDeriv 2 F y = E y := by
    rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    apply ((hDE y hy0 hy).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hN y hy0 hy] with z hz
    exact (hFD z hz.1 hz.2).deriv
  refine ⟨(hFD x hx0 hx).deriv,hSecond x hx0 hx,?_⟩
  rw [show (3 : ℕ) = 2+1 by decide,iteratedDeriv_succ]
  apply ((hEG x hx0 hx).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hN x hx0 hx] with z hz
  exact hSecond z hz.1 hz.2

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    ∀ b > 0, ∀ x > 0, x ≠ b →
      deriv (profile L q r W V b) x =
        r*(deriv W x+r*convolution (deriv W) V b x)/(phi L (q+r)*g L q r W b) -
          r*Wbar V (x-b) ∧
      iteratedDeriv 2 (profile L q r W V b) x =
        r*(iteratedDeriv 2 W x+r*V (x-b)*deriv W b+
          r*convolution (iteratedDeriv 2 W) V b x)/(phi L (q+r)*g L q r W b) -
          r*V (x-b) ∧
      iteratedDeriv 3 (profile L q r W V b) x =
        r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
          r*V (x-b)*iteratedDeriv 2 W b+
          r*convolution (iteratedDeriv 3 W) V b x)/(phi L (q+r)*g L q r W b) -
          r*deriv V (x-b) := by
  have hK := remark3_2 L hL q r hq hr W V hW hV hcm
  have hw := hK.2.2.1
  have hv := hK.2.2.2.1
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hVdiff (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ V t :=
    (hv.differentiableOn (by simp) t ht).differentiableAt (Ioi_mem_nhds ht)
  have he (j : ℕ) : EqOn (iteratedDeriv j W) (iteratedDerivWithin j W (Ioi 0)) (Ioi 0) :=
    (iteratedDerivWithin_of_isOpen hS).symm
  have hD (j : ℕ) (_ : j ≤ 2) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t := by
    have H := (hw.differentiableOn_iteratedDerivWithin (m:=j)
      (by simp) hS.uniqueDiffOn).congr (he j)
    rw [iteratedDeriv_succ]
    exact ((H t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hC (j : ℕ) (_ : j ≤ 3) : ContinuousOn (iteratedDeriv j W) (Ioi 0) :=
    (hw.continuousOn_iteratedDerivWithin (m:=j) (by simp) hS.uniqueDiffOn).congr (he j)
  intro b hb
  exact profileDerivativesLocal W V r (phi L (q+r)*g L q r W b) b hb
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hVdiff hD hC


