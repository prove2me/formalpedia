-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonRSlit_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:43:27.155378+00:00
-- url     : https://prove2.me/submissions/1a4e2bcc-ca61-422b-9eb6-253b808fa675

module
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Theorems.hex_40.hex_fe.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit_comp
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_91.hex_ac.Thm_DirichletTransform_isOpen_carlsonRSlitDomain
attribute [local fun_prop] Convexity.StdSimplex.continuous_map



set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution :
    AnalyticOnNhd ℂ (fun p : Option (ι ⊕ ι) → ℂ =>
      regCarlsonRSlit (p none) (fun i => p (some (.inl i))) (fun i => p (some (.inr i))))
      {p | (fun i => p (some (.inr i))) ∈ carlsonRSlitDomain} := by
  apply analyticOnNhd_regCarlsonRSlit_comp
    (isOpen_carlsonRSlitDomain.preimage (by fun_prop))
  · exact fun p _ => (ContinuousLinearMap.proj none : (Option (ι ⊕ ι) → ℂ) →L[ℂ] ℂ).analyticAt p
  · intro p _
    exact analyticAt_pi_iff.mpr fun i =>
      (ContinuousLinearMap.proj (some (Sum.inl i : ι ⊕ ι)) : (Option (ι ⊕ ι) → ℂ) →L[ℂ] ℂ).analyticAt p
  · intro p _
    exact analyticAt_pi_iff.mpr fun i =>
      (ContinuousLinearMap.proj (some (Sum.inr i : ι ⊕ ι)) : (Option (ι ⊕ ι) → ℂ) →L[ℂ] ℂ).analyticAt p
  · exact fun _ hp => hp
end DirichletTransform
