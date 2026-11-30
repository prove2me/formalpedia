-- Prove2me | solution 1 for PositivityTheory.HtPt.Gh.mem_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:22:54.870975+00:00
-- url     : https://prove2.me/submissions/65668def-5766-458e-a74b-28fca07b3563

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_cb.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelAlg
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gh
open Module NumberField GlobalTheory.CompanionTheory.Ar
namespace PositivityTheory.HtPt.Gh
theorem _root_.solution {R V O : Type} [CommRing R] [AddCommGroup V] [Module R V] [CommRing O]
    {ρ : O →+* Module.End R V} {χ : O →+* R} {x : V} :
    x ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ ↔ ∀ a, ρ a x = χ a • x := by
  simp [GlobalTheory.CompanionTheory.Ar.eigSp, Submodule.mem_iInf, sub_eq_zero]
end PositivityTheory.HtPt.Gh
