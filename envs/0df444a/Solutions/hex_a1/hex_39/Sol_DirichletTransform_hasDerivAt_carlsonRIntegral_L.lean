-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_carlsonRIntegral_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:20:46.29824+00:00
-- url     : https://prove2.me/submissions/24dffb42-5383-4734-8a01-235a7ee068fa

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Theorems.hex_2e.hex_df.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_L

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s => carlsonRIntegral s b z) (carlsonLIntegral t b z) t :=
  (hasDerivAt_regCarlsonRIntegral_L t hb hz).const_mul _
end DirichletTransform
