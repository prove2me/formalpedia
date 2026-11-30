-- Prove2me | solution 1 for PositivityTheory.HtPt.Famproj.eigProj_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:46:21.958684+00:00
-- url     : https://prove2.me/submissions/88ccb5d3-b62e-4d74-8dd6-e9b7679c06d2

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution {Ω L : Type} [Field Ω] [AddCommGroup L] [Module Ω L] {E : Type} [Field E] [NumberField E]
    (ρ : 𝓞 E →+* Module.End Ω L) (ρ' : 𝓞 E →+* Module.End Ω (Module.Dual Ω L))
    (h : ∀ a w, ρ' a w = w ∘ₗ ρ a) (σ : E →+* Ω) (w : Module.Dual Ω L) (e : L) :
    eigProj ρ' σ w e = w (eigProj ρ σ e) := by
  simp [eigProj, h]
end PositivityTheory.HtPt.Famproj
