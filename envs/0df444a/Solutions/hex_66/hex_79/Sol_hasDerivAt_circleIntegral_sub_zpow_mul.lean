-- Prove2me | solution 1 for hasDerivAt_circleIntegral_sub_zpow_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:28.843851+00:00
-- url     : https://prove2.me/submissions/8a1ab741-f2ea-4c3a-8f59-eabd9d51cd01

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_3f.hex_97.Thm_hasDerivAt_integral_of_continuousOn_compact
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Metric Filter Set
open scoped Topology
public section
noncomputable section
theorem _root_.solution
    {c w : ℂ} {R : ℝ} (hR : 0 ≤ R) (hw : w ∈ ball c R)
    {f : ℂ → ℂ} (hf : ContinuousOn f (sphere c R)) (n : ℕ) :
    HasDerivAt (fun w => ∮ s in C(c, R), (s - w) ^ (-(n + 1 : ℤ)) * f s)
      (((n : ℂ) + 1) * ∮ s in C(c, R), (s - w) ^ (-((n + 1 : ℕ) + 1 : ℤ)) * f s) w := by
  have hkernel (k : ℕ) : ContinuousOn (fun p : ℂ × ℝ =>
      (circleMap c R p.2 - p.1) ^ (-(k + 1 : ℤ)))
      (ball c R ×ˢ Icc 0 (2 * Real.pi)) := by
    exact (((continuous_circleMap c R).comp continuous_snd).sub continuous_fst).continuousOn.zpow₀ _
      (fun p hp => Or.inl (sub_ne_zero.mpr (circleMap_ne_mem_ball hp.1 p.2)))
  have hcircle : ContinuousOn (fun p : ℂ × ℝ => deriv (circleMap c R) p.2)
      (ball c R ×ˢ Icc 0 (2 * Real.pi)) := by
    simp only [deriv_circleMap]
    fun_prop
  have hfun : ContinuousOn (fun p : ℂ × ℝ => f (circleMap c R p.2))
      (ball c R ×ˢ Icc 0 (2 * Real.pi)) :=
    hf.comp ((continuous_circleMap c R).comp continuous_snd).continuousOn
      (fun p _ => circleMap_mem_sphere c hR p.2)
  have h := hasDerivAt_integral_of_continuousOn_compact
    (μ := volume) (K := Icc 0 (2 * Real.pi))
    (F := fun w θ => deriv (circleMap c R) θ *
      ((circleMap c R θ - w) ^ (-(n + 1 : ℤ)) * f (circleMap c R θ)))
    (F' := fun w θ => ((n : ℂ) + 1) * (deriv (circleMap c R) θ *
      ((circleMap c R θ - w) ^ (-((n + 1 : ℕ) + 1 : ℤ)) * f (circleMap c R θ))))
    isCompact_Icc isOpen_ball hw
    (hcircle.mul ((hkernel n).mul hfun))
    (continuousOn_const.mul (hcircle.mul ((hkernel (n + 1)).mul hfun))) ?_
  · simpa only [circleIntegral_def_Icc, smul_eq_mul, integral_const_mul] using h
  intro x hx θ _
  have hd := (hasDerivAt_zpow (-(n + 1 : ℤ)) (circleMap c R θ - x)
    (Or.inl (sub_ne_zero.mpr (circleMap_ne_mem_ball hx θ)))).comp x
      ((hasDerivAt_id x).const_sub (circleMap c R θ))
  have hexp : -(n + 1 : ℤ) - 1 = -((n + 1 : ℕ) + 1 : ℤ) := by omega
  have hd' : HasDerivAt (fun w => (circleMap c R θ - w) ^ (-(n + 1 : ℤ)))
      (((n : ℂ) + 1) * (circleMap c R θ - x) ^ (-((n + 1 : ℕ) + 1 : ℤ))) x := by
    simpa only [Function.comp_def, id_eq, hexp, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, mul_neg_one, neg_mul, neg_neg] using hd
  convert (hd'.mul_const (f (circleMap c R θ))).const_mul (deriv (circleMap c R) θ) using 1
  · rfl
  · ring
