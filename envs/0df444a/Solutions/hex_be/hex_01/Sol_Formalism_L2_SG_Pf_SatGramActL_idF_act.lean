-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.idF_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:14:48.200774+00:00
-- url     : https://prove2.me/submissions/5538eadf-0018-4670-87b1-5ddf835ff94b

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Theorems.hex_a2.hex_4e.Thm_Formalism_L2_SG_Pf_SatGramActL_isometry_fix_flagAnisotropicVector_of_fix_frame
import Theorems.hex_2d.hex_2e.Thm_Formalism_L2_SG_Pf_Level_inv_fix
import Theorems.hex_e1.hex_48.Thm_Formalism_L2_SG_Pf_SatGramActL_fix_e
import Theorems.hex_db.hex_a8.Thm_Formalism_L2_SG_Pf_SatGramActL_fix_xsp
import Theorems.hex_e7.hex_3f.Thm_Formalism_L2_SG_Pf_SatGramActL_inv_fix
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
open Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {Λ : Submodule (𝓞 E) S.V}
  {r : ℕ} {T T' : E} {F : LFlag S r T}
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution {β : S.V ≃ₗ[E] S.V} (hβ : β ∈ Saturated.AutF Λ F) {F₁ : LFlag S r T'} (h : IsIdF Λ F F₁) :
    IsIdF Λ F (Saturated.act ⟨β, hβ⟩ F₁) := by
  obtain ⟨n, hn, he, hz⟩ := h
  refine ⟨β * n * β⁻¹, nlam_conj hβ hn, fun a => ?_, ?_⟩
  · show β (n (β⁻¹ (F.fl.e a))) = β (F₁.fl.e a)
    rw [inv_fix (fix_e hβ a), he a]
  · show β (n (β⁻¹ F.fl.z)) - β F₁.fl.z ∈ Xsp F
    rw [inv_fix (isometry_fix_flagAnisotropicVector_of_fix_frame hβ), ← map_sub, fix_xsp hβ _ hz]
    exact hz
end Formalism.L2.SG.Pf.SatGramActL
