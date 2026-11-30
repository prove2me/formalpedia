-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonRIntegral_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:16:42.553131+00:00
-- url     : https://prove2.me/submissions/700d1356-6359-4c6f-8c41-df1fe4a1c78f

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Theorems.hex_1f.hex_bb.Thm_DirichletTransform_analyticOnNhd_regCarlsonRIntegral_exponent

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun t ↦ carlsonRIntegral t b z) Set.univ := by
  exact analyticOnNhd_const.mul (analyticOnNhd_regCarlsonRIntegral_exponent hb hz)
end DirichletTransform
