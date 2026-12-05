-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.mellin_joint_integrable_from_transition_mgf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:57:32.77741+00:00
-- url     : https://prove2.me/submissions/69f802ce-3dbd-4451-9f1a-01defca8c008

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Theorems.hex_62.hex_cd.Thm_Kyprianou_Ch08_StageB_mellin_positive_dilation

open MeasureTheory Set Function
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (A : ℝ → ℝ) (hA : Measurable A)
    (c y ν : ℝ) (hc : 0 < c)
    (hIy : IntegrableOn (fun u : ℝ => Real.exp (u*y-A u) * u^(ν-1)) (Ioi 0))
    (hMGF : ∀ v : ℝ, 0 < v →
      Integrable (fun w => Real.exp (v*Z w)) P ∧
      (∫ w, Real.exp (v*Z w) ∂P) = Real.exp ((c*v)*y + A v - A (c*v))) :
    Integrable (fun p : Ω × ℝ => Real.exp (p.2*Z p.1-A p.2)*p.2^(ν-1))
      (P.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let K (w : Ω) (v : ℝ) := Real.exp (v*Z w-A v) * v^(ν-1)
  let L (v : ℝ) := Real.exp ((c*v)*y - A (c*v)) * v^(ν-1)
  have hKm : Measurable (uncurry K) := by
    dsimp [uncurry,K]
    fun_prop
  have hFac (w : Ω) (v : ℝ) : K w v = (Real.exp (-A v)*v^(ν-1)) * Real.exp (v*Z w) := by
    dsimp [K]
    rw [show v*Z w - A v = -A v + v*Z w by ring, Real.exp_add]
    ring
  have hKp (w : Ω) (v : ℝ) (hv : 0 < v) : 0 ≤ K w v :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hv.le _)
  have hIw (v : ℝ) (hv : 0 < v) : Integrable (fun w => K w v) P := by
    simp_rw [hFac]
    exact ((hMGF v hv).1).const_mul _
  have hEL (v : ℝ) (hv : 0 < v) : (∫ w, K w v ∂P) = L v := by
    simp_rw [hFac]
    rw [integral_const_mul, (hMGF v hv).2]
    calc
      _ = (Real.exp (-A v) * Real.exp ((c*v)*y + A v - A (c*v))) * v^(ν-1) := by ring
      _ = L v := by
        rw [← Real.exp_add]
        dsimp [L]
        congr 2
        ring
  obtain ⟨hLI,_⟩ := Kyprianou.Ch08.StageB.mellin_positive_dilation
    (fun u => Real.exp (u*y-A u)) c ν hc hIy
  have hL : Integrable L μ := hLI
  have hPath : Integrable (uncurry K) (P.prod μ) := by
    apply (integrable_prod_iff' hKm.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hIw),?_⟩
    apply hL.congr
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact ae_of_all _ fun v hv => by
      have hv' : 0 < v := hv
      have hn (w : Ω) : ‖K w v‖ = K w v := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hKp w v hv')]
      simp only [uncurry_apply_pair, hn]
      exact (hEL v hv').symm
  exact hPath
