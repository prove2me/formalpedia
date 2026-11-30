-- Prove2me | solution 1 for DirichletBridge.complexify_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:14.696582+00:00
-- url     : https://prove2.me/submissions/e8aedc5a-8365-4634-b464-b5a6f6c63667

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_f6.hex_f8.Thm_DiskNice_smul


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (hT : IsCompactOperator T) : IsCompactOperator (complexify Ω T) := by
  have hr : IsCompactOperator ((ofRealL2 Ω).comp (T.comp (reL2 Ω))) :=
    (hT.comp_clm (reL2 Ω)).clm_comp (ofRealL2 Ω)
  have hi : IsCompactOperator ((ofRealL2 Ω).comp (T.comp (imL2 Ω))) :=
    (hT.comp_clm (imL2 Ω)).clm_comp (ofRealL2 Ω)
  change IsCompactOperator (complexifyReal Ω T)
  exact hr.add (hi.smul Complex.I)
end DirichletBridge
