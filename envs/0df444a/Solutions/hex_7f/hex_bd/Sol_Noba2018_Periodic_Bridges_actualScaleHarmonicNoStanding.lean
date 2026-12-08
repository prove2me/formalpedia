-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.actualScaleHarmonicNoStanding
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:55:20.141675+00:00
-- url     : https://prove2.me/submissions/d19fce12-45fc-4760-bc5b-50bf513ae949

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_3e.hex_d4.Thm_Noba2018_Periodic_Bridges_firstScalePrimitiveNoStanding
import Theorems.hex_80.hex_3e.Thm_Noba2018_Periodic_Bridges_actualScalePrimitiveJumpDerivative
import Theorems.hex_b8.hex_0c.Thm_AvramDividend_Classical_avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (d : ℝ) (hd : 0 < d) (A : ℝ → ℝ) (hA : IsScaleFunction L d A)
    (hν : L.ν ≪ volume) (hAC : ContDiffOn ℝ 2 A (Ioi 0)) :
    ∀ x > 0, L.GeneratorIntegrable A x ∧ discountedGenerator L d A x = 0 := by
  let U := Wbar A
  have hAC1 := hAC.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨hAm,hn,hUZ,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveCausal A
    hA.1 hA.2.1 hA.2.2.2.1
  obtain ⟨hU,hUD,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives A
    hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1
  have hUC : ContDiffOn ℝ 2 U (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
    · exact fun x hx => (hUD x (show 0 < x from hx).ne').differentiableAt.differentiableWithinAt
    · exact hAC1.congr (fun x hx => (hUD x (show 0 < x from hx).ne').deriv)
  have he := Noba2018.Periodic.Bridges.firstScalePrimitiveNoStanding L hL d hd A hA hAC1
  have hAd : ContDiffOn ℝ 1 (deriv A) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).1 hAC).2.2
  have hIter (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
    simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := f))
  intro x hx
  obtain ⟨hInt,hJ⟩ := Noba2018.Periodic.Bridges.actualScalePrimitiveJumpDerivative
    L hν A hA.1 hAm hn hA.2.2.1 hAC hUZ hU hUC hUD x hx
  have hf1 : HasDerivAt A (deriv A x) x :=
    ((hAC1.differentiableOn_one x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hUD2 : HasDerivAt (deriv U) (deriv A x) x := by
    apply hf1.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (hUD t (show 0 < t from ht).ne').deriv
  have hf2 : HasDerivAt (deriv A) (iteratedDeriv 2 A x) x := by
    rw [hIter]
    exact ((hAd.differentiableOn_one x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hUD3 : HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 2 A x) x := by
    apply hf2.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv L d A hA t ht
  have hΓ : HasDerivAt (discountedGenerator L d U) (discountedGenerator L d A x) x :=
    (((hUD3.const_mul (L.σ^2/2)).add (hUD2.const_mul L.c)).add hJ).sub
      ((hUD x hx.ne').const_mul d)
  have h0 : HasDerivAt (discountedGenerator L d U) 0 x := by
    apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact he t ht
  exact ⟨hInt,hΓ.unique h0⟩
