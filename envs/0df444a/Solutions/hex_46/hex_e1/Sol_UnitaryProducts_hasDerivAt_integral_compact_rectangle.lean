-- Prove2me | solution 1 for UnitaryProducts.hasDerivAt_integral_compact_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:29.743753+00:00
-- url     : https://prove2.me/submissions/4a772a3e-757d-499b-8490-42f1bfc7bf14

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian

set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
open MeasureTheory Filter
open scoped Topology
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
omit [CompleteSpace A]
namespace UnitaryProducts
theorem _root_.solution {F F' : ℝ → ℝ → A} {a b s : ℝ}
    (hs : s ∈ Ioo a b)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hF' : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hd : ∀ x ∈ Ioo a b, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ F y t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t : ℝ in (0 : ℝ)..1, F x t)
      (∫ t : ℝ in (0 : ℝ)..1, F' s t) s := by
  have hx (x : ℝ) (hx : x ∈ Icc a b) : ContinuousOn (F x) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨hx, ht⟩)
  have hx' (x : ℝ) (hx : x ∈ Icc a b) : ContinuousOn (F' x) (Icc (0 : ℝ) 1) :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨hx, ht⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have hU : Set.uIoc (0 : ℝ) 1 = Ioc (0 : ℝ) 1 := Set.uIoc_of_le (by norm_num)
  have hK : Set.uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo a b) (bound := fun _ ↦ C) (isOpen_Ioo.mem_nhds hs) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx0
    rw [hU]
    exact ((hx x ⟨hx0.1.le, hx0.2.le⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · exact (hK.symm ▸ hx s ⟨hs.1.le, hs.2.le⟩).intervalIntegrable
  · rw [hU]
    exact ((hx' s ⟨hs.1.le, hs.2.le⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · exact Filter.Eventually.of_forall fun t ht x hx0 ↦
      hC (x, t) ⟨⟨hx0.1.le, hx0.2.le⟩, Ioc_subset_Icc_self (hU ▸ ht)⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t ht x hx0 ↦
      hd x hx0 t (Ioc_subset_Icc_self (hU ▸ ht))
end UnitaryProducts
