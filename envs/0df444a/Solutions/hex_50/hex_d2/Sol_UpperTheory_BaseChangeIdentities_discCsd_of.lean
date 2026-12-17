-- Prove2me | solution 1 for UpperTheory.BaseChangeIdentities.discCsd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:30:58.693102+00:00
-- url     : https://prove2.me/submissions/1e3fca4f-6eb4-4891-8e2e-e78d79c35687

import Definitions.hex_97.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_Narrow
import Definitions.hex_54.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BcSpeh
import Definitions.hex_db.hex_32.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowSpeh
import Theorems.hex_06.hex_80.Thm_UpperTheory_BaseChangeIdentities_ascEmb_mul_eq
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_0c.hex_3d.Thm_GlobalTheory_BcSpehProof_hasInfCharGL_unique
import Theorems.hex_20.hex_0f.Thm_GlobalTheory_BcSpehProof_spehInf_eq
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_78.hex_6f.Thm_GlobalTheory_DiscreteSpectrumCM_hasInfCharGL_unique
import Theorems.hex_aa.hex_a6.Thm_GlobalTheory_DiscreteSpectrumCM_isSpehQuot_of_isSpeh
import Theorems.hex_73.hex_c8.Thm_GlobalTheory_DiscreteSpectrumCM_isUnitarisable_of_isSpeh_one
import Theorems.hex_8d.hex_01.Thm_GlobalTheory_DiscreteSpectrumCM_spehInf_eq
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_58.hex_61.Thm_GlobalTheory_T_discreteAutomorphicRepGL_localComponent_isUnitarisable
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_20.hex_b9.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_inf
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_1e.hex_2f.Thm_PI_SmithWork_Eqv_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh GlobalTheory.BcSpehProof
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcN
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.DiscreteSpectrumCM
open UpperTheory UpperTheory.BaseChangeIdentities
namespace UpperTheory.BaseChangeIdentities
theorem _root_.solution : AscComp →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], DiscCsd E := by
  intro H E _ _ _ N hN V hV hc
  obtain ⟨a, d, π, -, hπ, hcs, hS⟩ := hc
  have hSp := hS
  obtain ⟨h, -⟩ := hSp
  have hda : d * a = N := ascEmb_mul_eq hS
  have ha : 1 ≤ a := Nat.pos_of_mul_pos_left (by omega : 0 < d * a)
  have hC := (H E N hN).2 V hV a d π hπ hS
  obtain ⟨V₁, hV₁, hS₁⟩ := (H E a ha).1 a π rfl hπ
  have hC₁ := (H E a ha).2 V₁ hV₁ a 1 π hπ hS₁
  refine ⟨a, d, h, π, hcs, fun w σ' hσ' => ?_, fun τ m' hm' => ?_⟩
  · refine ⟨GlobalTheory.T.discreteAutomorphicRepGL_localComponent_isUnitarisable E N V hV w σ' hσ', ?_⟩
    obtain ⟨σ, -, hσ, -⟩ := hC.exLoc w
    obtain ⟨-, τ, -, hτ⟩ := hC₁.exLoc w
    refine ⟨σ, hσ, isUnitarisable_of_isSpeh_one σ.smooth σ.irred (hC₁.loc w σ τ hσ hτ)
      (GlobalTheory.T.discreteAutomorphicRepGL_localComponent_isUnitarisable E a V₁ hV₁ w τ hτ), isSpehQuot_of_isSpeh h σ σ' (hC.loc w σ σ' hσ hσ')⟩
  · obtain ⟨m, hm, hm''⟩ := hC.inf τ
    exact ⟨m, hm, (GlobalTheory.DiscreteSpectrumCM.hasInfCharGL_unique hV.ne_bot hm' hm'').trans (GlobalTheory.DiscreteSpectrumCM.spehInf_eq d m)⟩
end UpperTheory.BaseChangeIdentities
