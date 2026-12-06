-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NodeSep.nodeMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:47:51.635295+00:00
-- url     : https://prove2.me/submissions/92720f1c-009e-4d90-a70e-fda05728d201

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_4c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRangeOfKer
import Definitions.hex_ab.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmVecTranslate
import Theorems.hex_88.hex_ee.Thm_GlobalTheory_CompanionTheory_NodeSep_exists_y
import Theorems.hex_e9.hex_92.Thm_GlobalTheory_CompanionTheory_NodeSep_smVec_translate
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_CompanionTheory_NodeSep_node_unip
import Theorems.hex_cf.hex_fc.Thm_GlobalTheory_CompanionTheory_NodeSep_node_tens
import Theorems.hex_b8.hex_33.Thm_GlobalTheory_CompanionTheory_NodeSep_node_fin
import Theorems.hex_5a.hex_ff.Thm_GlobalTheory_CompanionTheory_NodeSep_smooth_slice
import Theorems.hex_fe.hex_2e.Thm_GlobalTheory_CompanionTheory_NodeSep_smVec_sub
import Theorems.hex_b6.hex_d1.Thm_GlobalTheory_CompanionTheory_NodeSep_exists_ind
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a3.hex_b5.Thm_GlobalTheory_CompanionTheory_NodeSep_prodFn_prodInv
import Theorems.hex_68.hex_b4.Thm_GlobalTheory_CompanionTheory_NodeSep_sl_apply
import Theorems.hex_dd.hex_57.Thm_GlobalTheory_CompanionTheory_NodeSep_sl_fin
import Theorems.hex_c3.hex_a1.Thm_GlobalTheory_CompanionTheory_NodeSep_tens_sep
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_28.hex_a5.Thm_GlobalTheory_LieTensor_exists_decomp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_24.hex_90.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_exists_decomp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open GlobalTheory.CompanionTheory.NodeSep PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory.CompanionTheory.NodeSep
namespace GlobalTheory.CompanionTheory.NodeSep
theorem _root_.solution : PositivityTheory.Rg.BcB.F.RS.NodeMod := by
  intro E _ _ _ r s t₁ t₂ w X Y _ _ _ _ τ₁ τ₂ H₁ H₂
  obtain ⟨h₁, J₁, L₁, e₁, p₁⟩ := H₁
  obtain ⟨h₂, J₂, L₂, e₂, p₂⟩ := H₂
  have ex := fun (j : J₁ × J₂ × Kinf E (r + s) × {y : GL (Fin (r + s)) (Af E) // GeneralLinearGroup.map (pLoc E w) y = 1}) =>
    exists_ind (t₁ := t₁) (t₂ := t₂) h₁ h₂ (L₁ j.1) (L₂ j.2.1) τ₁ τ₂ (fun g x hx hs => e₁ j.1 g x hx hs)
      (fun g x hx hs => e₂ j.2.1 g x hx hs) j.2.2.1 j.2.2.2.2
  choose Λ hΛ using ex
  refine ⟨fun g φ hφ => node_fin hφ _, _, Λ, fun j g φ hφ hs => ?_, fun φ hφ hs h0 => ?_⟩
  · refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    have hρ : ((finRep E (r + s)).comp (locGL E (r + s) w)) g φ ∈ (Tr.node t₁ t₂).space :=
      node_fin hφ (locGL E (r + s) w g)
    have hs' := smVec_translate ((finRep E (r + s)).comp (locGL E (r + s) w)) hs g
    have a1 := hΛ j _ hρ hs' x
    have a2 := hΛ j _ hφ hs (x * g)
    have e : sl j.2.2.1 (j.2.2.2.1 * locGL E (r + s) w x) (((finRep E (r + s)).comp (locGL E (r + s) w)) g φ) =
        sl j.2.2.1 (j.2.2.2.1 * locGL E (r + s) w (x * g)) φ := by
      rw [MonoidHom.comp_apply, sl_fin, map_mul, mul_assoc]
    rw [e] at a1
    exact a1.trans a2.symm
  · have hz : ∀ (k : Kinf E (r + s)) (g₀ : GL (Fin (r + s)) (Af E)) (m : GA E r × GA E s),
        φ.1 (lev (Ad E) r s m * cf (r + s) k g₀) = 0 := by
      intro k g₀ m
      obtain ⟨y, h, hy, rfl⟩ := exists_y w g₀
      have hx0 : prodInv t₁.space t₂.space (sl k (y * locGL E (r + s) w h) φ) = 0 := by
        refine tens_sep (GlobalTheory.PRep.sub _ t₁.space h₁) (GlobalTheory.PRep.sub _ t₂.space h₂)
          (fun j => L₁ j ∘ₗ t₁.space.subtype) (fun j => L₂ j ∘ₗ t₂.space.subtype)
          (fun a ha hj => Subtype.ext (p₁ a.1 a.2 (smVec_sub h₁ ha) hj))
          (fun a ha hj => Subtype.ext (p₂ a.1 a.2 (smVec_sub h₂ ha) hj))
          (smooth_slice h₁ h₂ hφ hs k hy h) fun j₁ j₂ => ?_
        have := hΛ (j₁, j₂, k, ⟨y, hy⟩) φ hφ hs h
        rw [h0] at this
        exact this.symm
      have hsl : sl k (y * locGL E (r + s) w h) φ = 0 := by
        rw [← prodFn_prodInv (node_tens hφ k _), hx0, map_zero]
      have := congrFun hsl m
      rw [sl_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (Units.ne_zero _)
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨v, m, k, g, rfl⟩ := exists_decomp x
    rw [mul_assoc, node_unip hφ]
    exact hz k g m
end GlobalTheory.CompanionTheory.NodeSep
