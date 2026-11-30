-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonLIntegral_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:56:10.337709+00:00
-- url     : https://prove2.me/submissions/b82e3b23-a819-4d68-9837-c45ec56781f5

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Theorems.hex_2e.hex_df.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_L
public import Theorems.hex_1f.hex_bb.Thm_DirichletTransform_analyticOnNhd_regCarlsonRIntegral_exponent


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun t => regCarlsonLIntegral t b z) Set.univ := by
  have heq : (fun t => regCarlsonLIntegral t b z) =
      deriv (fun t => regCarlsonRIntegral t b z) :=
    funext fun t => (hasDerivAt_regCarlsonRIntegral_L t hb hz).deriv.symm
  rw [heq]
  exact (analyticOnNhd_regCarlsonRIntegral_exponent hb hz).deriv
end DirichletTransform
