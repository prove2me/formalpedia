-- Prove2me | solution 1 for DirichletTransform.analyticAt_carlsonPartialDeriv_regCarlsonRSlit_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:00:27.347415+00:00
-- url     : https://prove2.me/submissions/6e38acbe-2ee5-4483-a228-c6876abea1bb

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
public import Theorems.hex_6b.hex_06.Thm_DirichletTransform_analyticOnNhd_carlsonPartialDeriv_regCarlsonRSlit_joint

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {b z : E → ι → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hb : AnalyticAt ℂ b p) (hz : AnalyticAt ℂ z p)
    (hslit : z p ∈ carlsonRSlitDomain) (i : ι) :
    AnalyticAt ℂ (fun q => carlsonPartialDeriv i (regCarlsonRSlit (t q) (b q)) (z q)) p := by
  let f : E → Option (ι ⊕ ι) → ℂ := fun q k => k.elim (t q) (Sum.elim (b q) (z q))
  have hf : AnalyticAt ℂ f p := by
    apply analyticAt_pi_iff.mpr
    intro k
    cases k with
    | none => exact ht
    | some k =>
      cases k with
      | inl j => exact (analyticAt_pi_iff.mp hb) j
      | inr j => exact (analyticAt_pi_iff.mp hz) j
  exact (analyticOnNhd_carlsonPartialDeriv_regCarlsonRSlit_joint i (f p) hslit).comp_of_eq hf rfl
end DirichletTransform
