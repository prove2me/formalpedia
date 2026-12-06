-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NodeSep.tens_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:42:21.000512+00:00
-- url     : https://prove2.me/submissions/c66d2d4c-c316-40a5-9400-7ccb2e2651cb

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_4c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRangeOfKer
import Definitions.hex_ab.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmVecTranslate
import Theorems.hex_33.hex_bd.Thm_GlobalTheory_CompanionTheory_NodeSep_cc_lw
import Theorems.hex_c5.hex_e0.Thm_GlobalTheory_CompanionTheory_NodeSep_parab_dec
import Theorems.hex_7f.hex_d9.Thm_GlobalTheory_CompanionTheory_NodeSep_sl_law
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_CompanionTheory_NodeSep_node_unip
import Theorems.hex_cf.hex_fc.Thm_GlobalTheory_CompanionTheory_NodeSep_node_tens
import Theorems.hex_5a.hex_ff.Thm_GlobalTheory_CompanionTheory_NodeSep_smooth_slice
import Theorems.hex_fe.hex_2e.Thm_GlobalTheory_CompanionTheory_NodeSep_smVec_sub
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a3.hex_b5.Thm_GlobalTheory_CompanionTheory_NodeSep_prodFn_prodInv
import Theorems.hex_d2.hex_48.Thm_GlobalTheory_CompanionTheory_NodeSep_prodFn_rt
import Theorems.hex_00.hex_8f.Thm_GlobalTheory_CompanionTheory_NodeSep_tens_equiv
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NodeSep
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ} {t₁ : Tr E r} {t₂ : Tr E s} {w : Pl E}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.CompanionTheory.NodeSep
theorem _root_.solution (h₁ : ∀ g, ∀ x ∈ t₁.space, ((finRep E r).comp (locGL E r w)) g x ∈ t₁.space)
    (h₂ : ∀ g, ∀ x ∈ t₂.space, ((finRep E s).comp (locGL E s w)) g x ∈ t₂.space)
    (ℓ₁ : Sm E r →ₗ[ℂ] X) (ℓ₂ : Sm E s →ₗ[ℂ] Y) (τ₁ : Representation ℂ (GLw r w) X) (τ₂ : Representation ℂ (GLw s w) Y)
    (e₁ : ∀ g, ∀ x ∈ t₁.space, SmVec ((finRep E r).comp (locGL E r w)) x → ℓ₁ (((finRep E r).comp (locGL E r w)) g x) = τ₁ g (ℓ₁ x))
    (e₂ : ∀ g, ∀ x ∈ t₂.space, SmVec ((finRep E s).comp (locGL E s w)) x → ℓ₂ (((finRep E s).comp (locGL E s w)) g x) = τ₂ g (ℓ₂ x))
    {φ : Sm E (r + s)} (hφ : φ ∈ (Tr.node t₁ t₂).space) (hs : SmVec ((finRep E (r + s)).comp (locGL E (r + s) w)) φ)
    (k : Kinf E (r + s)) {y : GL (Fin (r + s)) (Af E)} (hy : GeneralLinearGroup.map (pLoc E w) y = 1)
    (p : GlobalTheory.SmGL.parab (w.adicCompletion E) (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)))) (g : GLw (r + s) w) :
    TensorProduct.map (ℓ₁ ∘ₗ t₁.space.subtype) (ℓ₂ ∘ₗ t₂.space.subtype)
        (prodInv t₁.space t₂.space (sl k (y * locGL E (r + s) w (p.1 * g)) φ)) =
      ((GlobalTheory.SmGL.twist ((GlobalTheory.SmGL.extTensor τ₁ τ₂).comp
          (GlobalTheory.SmGL.leviTwo (w.adicCompletion E) (Fin r) (Fin s)).symm.toMonoidHom)
          (GlobalTheory.SmGL.deltaHalf (w.adicCompletion E) (GlobalTheory.SmGL.Two (Fin r) (Fin s)))).comp
          (GlobalTheory.SmGL.leviProj (w.adicCompletion E) (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s))))) p
        (TensorProduct.map (ℓ₁ ∘ₗ t₁.space.subtype) (ℓ₂ ∘ₗ t₂.space.subtype)
          (prodInv t₁.space t₂.space (sl k (y * locGL E (r + s) w g) φ))) := by
  obtain ⟨u, m₀, hp, hl⟩ := parab_dec p
  set x := prodInv t₁.space t₂.space (sl k (y * locGL E (r + s) w g) φ) with hxd
  have hx : prodFn t₁.space t₂.space x = sl k (y * locGL E (r + s) w g) φ := prodFn_prodInv (node_tens hφ k _)
  have hx' := prodFn_prodInv (node_tens hφ k (y * locGL E (r + s) w (p.1 * g)))
  have key : prodInv t₁.space t₂.space (sl k (y * locGL E (r + s) w (p.1 * g)) φ) =
      ((cc E r s (lw w m₀) : ℂˣ) : ℂ) • GlobalTheory.SmGL.extTensor (GlobalTheory.PRep.sub _ t₁.space h₁) (GlobalTheory.PRep.sub _ t₂.space h₂) m₀ x := by
    apply prodFn_injective
    funext m
    rw [hx', map_smul, Pi.smul_apply, prodFn_rt, hx, hp]
    exact sl_law w (fun a b => node_unip hφ a b) k hy u m₀ g m
  rw [key, map_smul, tens_equiv (GlobalTheory.PRep.sub _ t₁.space h₁) (GlobalTheory.PRep.sub _ t₂.space h₂) τ₁ τ₂ _ _
    (fun g a ha => e₁ g a.1 a.2 (smVec_sub h₁ ha)) (fun g a ha => e₂ g a.1 a.2 (smVec_sub h₂ ha))
    (smooth_slice h₁ h₂ hφ hs k hy g) m₀]
  change _ = ((GlobalTheory.SmGL.deltaHalf (w.adicCompletion E) (GlobalTheory.SmGL.Two (Fin r) (Fin s))
      (GlobalTheory.SmGL.leviProj (w.adicCompletion E) _ p) : ℂˣ) : ℂ) •
    (GlobalTheory.SmGL.extTensor τ₁ τ₂) ((GlobalTheory.SmGL.leviTwo (w.adicCompletion E) (Fin r) (Fin s)).symm
      (GlobalTheory.SmGL.leviProj (w.adicCompletion E) _ p)) _
  rw [hl, MulEquiv.symm_apply_apply, cc_lw]
end GlobalTheory.CompanionTheory.NodeSep
