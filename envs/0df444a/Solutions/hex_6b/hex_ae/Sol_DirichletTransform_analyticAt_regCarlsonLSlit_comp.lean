-- Prove2me | solution 1 for DirichletTransform.analyticAt_regCarlsonLSlit_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:56:51.000475+00:00
-- url     : https://prove2.me/submissions/7ec081b2-aacb-4c53-b4bc-792fec96c881

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Theorems.hex_ba.hex_f6.Thm_DirichletTransform_analyticOnNhd_regCarlsonLSlit_joint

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
    (hslit : z p ∈ carlsonRSlitDomain) :
    AnalyticAt ℂ (fun q => regCarlsonLSlit (t q) (b q) (z q)) p := by
  let f : E → Option (ι ⊕ ι) → ℂ := fun q k => k.elim (t q) (Sum.elim (b q) (z q))
  have hf : AnalyticAt ℂ f p := by
    apply analyticAt_pi_iff.mpr
    intro k
    cases k with
    | none => exact ht
    | some k =>
      cases k with
      | inl i => exact (analyticAt_pi_iff.mp hb) i
      | inr i => exact (analyticAt_pi_iff.mp hz) i
  exact (analyticOnNhd_regCarlsonLSlit_joint (f p) hslit).comp_of_eq hf rfl
end DirichletTransform
