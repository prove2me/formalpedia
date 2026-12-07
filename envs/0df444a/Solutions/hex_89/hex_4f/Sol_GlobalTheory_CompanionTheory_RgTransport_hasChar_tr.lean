-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgTransport.hasChar_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:35:59.530482+00:00
-- url     : https://prove2.me/submissions/da0b4752-ae39-47fa-81c1-a4f5bf2846bb

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_87.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviSubspaceInvariantUnderBlocksStatement
import Definitions.hex_92.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalueStatement
import Definitions.hex_b8.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorQuotientQuantumDeterminantEigenStatement
import Definitions.hex_1b.hex_4b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTransport
import Theorems.hex_e3.hex_81.Thm_GlobalTheory_CompanionTheory_RgTransport_dualL_one
import Theorems.hex_db.hex_87.Thm_GlobalTheory_CompanionTheory_RgTransport_dualL_pow
import Theorems.hex_a6.hex_6f.Thm_GlobalTheory_CompanionTheory_RgTransport_qdet_tr
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgTransport
theorem _root_.solution (Y : GMod n) {χ : Fin n → ℂ} (hY : HasChar Y χ) : HasChar (trMod Y) χ := by
  obtain ⟨k, hk⟩ := hY
  refine ⟨k, fun c => ?_⟩
  have e : qdet (trMod Y).E (c + ((n : ℂ) - 1) / 2) = dualL Y.V (qdet Y.E (c + ((n : ℂ) - 1) / 2)) :=
    qdet_tr Y id Function.injective_id _
  have e3 : (dualL Y.V (qdet Y.E (c + ((n : ℂ) - 1) / 2)) -
      Formalism.QuantumDeterminants.capP χ c • (1 : Module.End ℂ (Module.Dual ℂ Y.V))) ^ k = 0 := by
    rw [← dualL_one, ← map_smul, ← map_sub, ← dualL_pow, hk c, map_zero]
  exact (congrArg (fun T : Module.End ℂ (Module.Dual ℂ Y.V) =>
    (T - Formalism.QuantumDeterminants.capP χ c • (1 : Module.End ℂ (Module.Dual ℂ Y.V))) ^ k) e).trans e3
end GlobalTheory.CompanionTheory.RgTransport
