-- Prove2me | solution 1 for DirichletTransform.continuousOn_singleIntegralKernel_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:21:47.395004+00:00
-- url     : https://prove2.me/submissions/c076e711-3859-4433-8d7f-c0842a95db49

module
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_9a.hex_d8.Thm_DirichletTransform_carlsonRSegment_mem_slitPlane
attribute [local fun_prop] Convexity.StdSimplex.continuous_map



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ContinuousOn (singleIntegralKernel b z) (Set.Icc 0 1) := by
  classical
  unfold singleIntegralKernel
  apply continuousOn_finsetProd
  intro i hi
  have hq : Continuous
      (fun u : ℝ => (1 - u : ℂ) + (u : ℂ) * z i) := by fun_prop
  exact hq.continuousOn.cpow continuousOn_const (fun u hu =>
    carlsonRSegment_mem_slitPlane hz hu i)
end DirichletTransform
