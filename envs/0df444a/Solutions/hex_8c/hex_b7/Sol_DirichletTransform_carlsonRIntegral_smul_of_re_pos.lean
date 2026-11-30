-- Prove2me | solution 1 for DirichletTransform.carlsonRIntegral_smul_of_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:32:36.189151+00:00
-- url     : https://prove2.me/submissions/b0150f15-5d10-4ade-8ff9-13bf4302ef10

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Theorems.hex_6f.hex_e8.Thm_DirichletTransform_regCarlsonRIntegral_smul_of_re_pos

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {a : ℂ} (ha : 0 < a.re)
    {b z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    carlsonRIntegral t b (fun i => a * z i) = a ^ t * carlsonRIntegral t b z := by
  unfold carlsonRIntegral
  rw [regCarlsonRIntegral_smul_of_re_pos t ha hz]
  ring
end DirichletTransform
