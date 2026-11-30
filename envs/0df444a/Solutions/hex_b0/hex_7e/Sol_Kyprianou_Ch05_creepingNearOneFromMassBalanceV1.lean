-- Prove2me | solution 1 for Kyprianou.Ch05.creepingNearOneFromMassBalanceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:29:36.027877+00:00
-- url     : https://prove2.me/submissions/d95bf940-563e-4e6b-82bf-484f35d8ca3f

import Theorems.hex_e2.hex_05.Thm_Kyprianou_Ch05_jumpMinIntegralTendstoZeroV1
import Theorems.hex_b2.hex_d9.Thm_Kyprianou_Ch05_jumpKernelBoundByTruncatedLevyV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Linarith
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    (p : ℝ → ℝ) (U Pi : Measure ℝ) [SigmaFinite U] [SigmaFinite Pi]
    (d eta : ℝ) (hd : 0 < d) (he : 0 ≤ eta)
    (hP : ∀ x : ℝ, 0 < x → 0 ≤ p x ∧ p x ≤ 1)
    (hU : U ≤ (ENNReal.ofReal d)⁻¹ • (volume : Measure ℝ))
    (hSupp : U (Iic 0) = 0)
    (hPi : Pi (Iic 0) = 0)
    (hInt : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min (1 : ℝ) z) ∂Pi) < ⊤)
    (hBal : ∀ x : ℝ, 0 < x → ENNReal.ofReal (p x) +
       jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x) +
       ENNReal.ofReal eta * U (Iic x) = 1) :
    Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1)  := by
  let c : ENNReal := (ENNReal.ofReal d)⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hd))
  have hL := jumpMinIntegralTendstoZeroV1 Pi hInt
  let g : ℝ → ENNReal := fun x =>
    c * (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min x z) ∂Pi) +
    ENNReal.ofReal eta * (c * ENNReal.ofReal x)
  have hg : Tendsto g (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
    have hx : Tendsto (fun x : ℝ => ENNReal.ofReal x) (nhdsWithin 0 (Ioi 0))
        (nhds 0) := by
      simpa using (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : nhdsWithin (0:ℝ) (Ioi 0) ≤ nhds 0)
    have h1 := ENNReal.Tendsto.const_mul hL (Or.inr hc)
    have h2 := ENNReal.Tendsto.const_mul hx (Or.inr hc)
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (show ENNReal.ofReal eta ≠ ⊤ from ENNReal.ofReal_ne_top))
    simpa [g] using h1.add h3
  have hbound (x : ℝ) (hx : 0 < x) :
      jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x) +
        ENNReal.ofReal eta * U (Iic x) ≤ g x := by
    have hJ := jumpKernelBoundByTruncatedLevyV1 U Pi c hc hU hPi x hx
    have hI : U (Iic x) ≤ c * ENNReal.ofReal x := by
      have hs : Iic x = Iic 0 ∪ Ioc 0 x := by
        ext z
        simp only [mem_Iic,mem_union,mem_Ioc]
        constructor
        · intro hz
          by_cases h : z ≤ 0
          · exact Or.inl h
          · exact Or.inr ⟨lt_of_not_ge h,hz⟩
        · rintro (h|h)
          · exact h.trans hx.le
          · exact h.2
      rw [hs]
      calc
        _ ≤ U (Iic 0) + U (Ioc 0 x) := measure_union_le _ _
        _ = U (Ioc 0 x) := by rw [hSupp,zero_add]
        _ ≤ (c • (volume : Measure ℝ)) (Ioc 0 x) := Measure.le_iff'.mp hU _
        _ = _ := by rw [Measure.smul_apply,smul_eq_mul,Real.volume_Ioc,sub_zero]
    exact add_le_add hJ (mul_le_mul_right hI _)
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  have hεe : ENNReal.ofReal ε > 0 := ENNReal.ofReal_pos.mpr hε
  have hev := hg.eventually (Iio_mem_nhds hεe)
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ,hδ,?_⟩
  intro x hx hdist
  have hgx : g x < ENNReal.ofReal ε := hnear ⟨hdist,hx⟩
  have hj := hbound x hx
  have hbal := hBal x hx
  have hle : ENNReal.ofReal (1-p x) ≤ g x := by
    rw [ENNReal.ofReal_sub 1 (hP x hx).1,ENNReal.ofReal_one]
    apply tsub_le_iff_right.mpr
    rw [← hbal,add_assoc,add_comm (ENNReal.ofReal (p x))]
    exact add_le_add_left hj _
  have hr := (ENNReal.ofReal_lt_ofReal_iff hε).mp (hle.trans_lt hgx)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hP x hx).2)]
  linarith
