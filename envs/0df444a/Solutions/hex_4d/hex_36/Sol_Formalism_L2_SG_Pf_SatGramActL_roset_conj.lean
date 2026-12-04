-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.roset_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:54:02.123578+00:00
-- url     : https://prove2.me/submissions/7ed68af6-3a68-476c-ad73-4668f31b1743

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Theorems.hex_33.hex_f5.Thm_Formalism_L2_SG_Pf_SatGramActL_nlam_conj
import Theorems.hex_d6.hex_f8.Thm_Formalism_L2_SG_Pf_nlam_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} {x0 : X.B.I.GA} {β : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hx : RatLink X x0 β) (hβ : β ∈ Saturated.AutF Λ (lf D (X.Fu u))) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    {y : X.B.I.Ginf} (hy : y ∈ ROset X (X.Fu u) (X.Fu u') Λ Λ' γ) :
    x0.1 * y * x0.1⁻¹ ∈ ROset X (X.Fu u) (X.Fu u') Λ Λ' (β * γ) := by
  obtain ⟨x, n, hxn, rfl, hn, hn'⟩ := hy
  refine ⟨x0 * x * x0⁻¹, β * n * β⁻¹,
    Formalism.L2.SG.Pf.ratLink_mul X (Formalism.L2.SG.Pf.ratLink_mul X hx hxn) (Formalism.L2.SG.Pf.ratLink_inv X hx), ?_,
    nlam_conj hβ hn, ?_⟩
  · rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv]
  · have e : (β * γ)⁻¹ * (β * n * β⁻¹) * (β * γ) = γ⁻¹ * n * γ := by group
    rw [e]; exact hn'
end Formalism.L2.SG.Pf.SatGramActL
