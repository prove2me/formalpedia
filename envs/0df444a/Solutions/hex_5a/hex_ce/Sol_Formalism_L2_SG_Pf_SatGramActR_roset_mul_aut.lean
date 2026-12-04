-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActR.roset_mul_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:11:26.570697+00:00
-- url     : https://prove2.me/submissions/2e702461-3a52-47a1-afbe-af0d2d745e96

import Mathlib
import Definitions.hex_5e.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActR
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Definitions.hex_ca.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLIota
import Definitions.hex_ed.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLChi
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_33.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightActionThreeFamilies
import Theorems.hex_33.hex_f5.Thm_Formalism_L2_SG_Pf_SatGramActL_nlam_conj
import Theorems.hex_d6.hex_f8.Thm_Formalism_L2_SG_Pf_nlam_conj
import Theorems.hex_4d.hex_e0.Thm_P2M_Formalism_L2_SG_Saturated_inv_mem_AutF__eb0c017b3b5e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open Matrix
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.SatGramRep
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
namespace Formalism.L2.SG.Pf.SatGramActR
theorem _root_.solution {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} {β : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hβ : β ∈ Formalism.L2.SG.Saturated.AutF Λ' (lf D F0')) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) :
    ROset X F0 F0' Λ Λ' (γ * β⁻¹) = ROset X F0 F0' Λ Λ' γ := by
  have hβi : β⁻¹ ∈ Formalism.L2.SG.Saturated.AutF Λ' (lf D F0') := Formalism.L2.SG.Saturated.inv_mem_AutF' hβ
  ext y
  constructor
  · rintro ⟨x, n, hx, hy, hn, hn'⟩
    refine ⟨x, n, hx, hy, hn, ?_⟩
    have := Formalism.L2.SG.Pf.SatGramActL.nlam_conj hβi hn'
    have e : β⁻¹ * ((γ * β⁻¹)⁻¹ * n * (γ * β⁻¹)) * β⁻¹⁻¹ = γ⁻¹ * n * γ := by group
    rwa [e] at this
  · rintro ⟨x, n, hx, hy, hn, hn'⟩
    refine ⟨x, n, hx, hy, hn, ?_⟩
    have := Formalism.L2.SG.Pf.SatGramActL.nlam_conj hβ hn'
    have e : β * (γ⁻¹ * n * γ) * β⁻¹ = (γ * β⁻¹)⁻¹ * n * (γ * β⁻¹) := by group
    rwa [e] at this
end Formalism.L2.SG.Pf.SatGramActR
