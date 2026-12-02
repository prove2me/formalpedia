-- Prove2me | solution 1 for UnitaryProducts.Prose.hasDerivWithinAt_Icc_of_continuous_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:39.570171+00:00
-- url     : https://prove2.me/submissions/c77ddf57-a86a-4954-b09b-fc62e63b9909

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
namespace UnitaryProducts.Prose
theorem _root_.solution {F G : ℝ → A} {a b : ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt F (G s) s) {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivWithinAt F (G s) (Icc a b) s := by
  have ht : Tendsto (fun x ↦ deriv F x) (𝓝[Ioo a b] s) (𝓝 (G s)) := by
    apply ((hG s hs).mono Ioo_subset_Icc_self).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hd x hx).deriv.symm
  have ht' : Tendsto (fun x ↦ fderiv ℝ F x) (𝓝[Ioo a b] s)
      (𝓝 (ContinuousLinearMap.toSpanSingleton ℝ (G s))) := by
    simp only [← toSpanSingleton_deriv]
    exact (ContinuousLinearMap.toSpanSingletonCLE : A ≃L[ℝ] (ℝ →L[ℝ] A)).continuous
      |>.continuousAt |>.tendsto |>.comp ht
  have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
    (convex_Ioo a b) isOpen_Ioo
    (fun x hx ↦ (hF x (by simpa [closure_Ioo hab.ne] using hx)).mono
      Ioo_subset_Icc_self) ht'
  rw [closure_Ioo hab.ne] at hh
  exact hh
end UnitaryProducts.Prose
