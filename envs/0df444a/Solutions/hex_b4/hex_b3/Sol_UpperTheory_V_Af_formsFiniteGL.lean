-- Prove2me | solution 1 for UpperTheory.V.Af.formsFiniteGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:23:44.16131+00:00
-- url     : https://prove2.me/submissions/6f2aa102-66ec-4ed5-b6ee-d1104905a6b2

import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_ea.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CoefficientSpans_FiniteCoeffSpan
import Definitions.hex_21.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFinite
import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_82.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_FormsFiniteGL
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_7e.hex_86.Thm_UpperTheory_V_Af_CoefficientSpans_charFinite_of
import Theorems.hex_b4.hex_75.Thm_UpperTheory_V_Af_CoefficientSpans_finite_of
import Theorems.hex_93.hex_b2.Thm_UpperTheory_V_Af_Fin_formsFinite
import Theorems.hex_29.hex_d5.Thm_UpperTheory_V_Cm_Zalg_eq_map
import Theorems.hex_b8.hex_ac.Thm_UpperTheory_V_Cm_center_UC
import Theorems.hex_e0.hex_bc.Thm_UpperTheory_V_Cm_infEmb_cptEq
import Theorems.hex_47.hex_e2.Thm_UpperTheory_V_Cm_isAutForm_iff
import Theorems.hex_19.hex_29.Thm_UpperTheory_V_Cm_uC_capC
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_Cm_uTC_mem_Zalg
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Af
theorem _root_.solution :
    GlobalTheory.Published.AutomorphicFormsFiniteGL := by
  refine CoefficientSpans.finite_of (CoefficientSpans.charFinite_of Fin.formsFinite) (fun E _ _ _ a φ h => (Cm.isAutForm_iff φ).1 h)
    (fun E _ _ _ a => ⟨(Cm.cptEq E a).symm, fun φ k g => ?_⟩)
    (fun E _ _ _ a z hz => ⟨Cm.uTC E a z, ?_, fun _ _ => rfl⟩)
  · obtain ⟨k, rfl⟩ := (Cm.cptEq E a).surjective k
    rw [MulEquiv.symm_apply_apply, Cm.infEmb_cptEq]
    rfl
  · have h := Cm.uTC_mem_Zalg hz
    rw [Cm.Zalg_eq_map, Cm.center_UC, AlgHom.map_adjoin] at h
    refine Algebra.adjoin_mono ?_ h
    rintro _ ⟨_, ⟨τ, u, rfl⟩, rfl⟩
    exact ⟨τ, u, Cm.uC_capC τ u⟩
end UpperTheory.V.Af
