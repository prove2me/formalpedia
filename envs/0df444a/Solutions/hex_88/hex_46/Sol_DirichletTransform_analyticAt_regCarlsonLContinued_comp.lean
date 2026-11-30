-- Prove2me | solution 1 for DirichletTransform.analyticAt_regCarlsonLContinued_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:41:33.738434+00:00
-- url     : https://prove2.me/submissions/158ad0ea-2847-4425-bb52-4d5daaedcb42

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Theorems.hex_4d.hex_8a.Thm_DirichletTransform_analyticOnNhd_regCarlsonLContinued_exponent_parameters

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {b : E → ι → ℂ} {p : E} {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hf : AnalyticAt ℂ f p) (hb : AnalyticAt ℂ b p) :
    AnalyticAt ℂ (fun w => regCarlsonLContinued (f w) z hz (b w)) p := by
  let g : E → Option ι → ℂ := fun w i => i.elim (f w) (b w)
  have hg : AnalyticAt ℂ g p := by
    apply analyticAt_pi_iff.mpr
    intro i
    cases i with
    | none => exact hf
    | some i => exact (analyticAt_pi_iff.mp hb) i
  exact (analyticOnNhd_regCarlsonLContinued_exponent_parameters hz (g p)
    (Set.mem_univ _)).comp hg
end DirichletTransform
