-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonRSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:38:34.384729+00:00
-- url     : https://prove2.me/submissions/9c18a278-2b38-4fad-96ef-aedea06c4672

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Theorems.hex_88.hex_3e.Thm_DirichletTransform_isCarlsonRSlitContinuation_regCarlsonRSlit

set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonRSlit t b) carlsonRSlitDomain :=
  (isCarlsonRSlitContinuation_regCarlsonRSlit t b).1
end DirichletTransform
