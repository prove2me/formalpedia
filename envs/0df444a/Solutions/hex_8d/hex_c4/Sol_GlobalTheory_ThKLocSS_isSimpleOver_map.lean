-- Prove2me | solution 1 for GlobalTheory.ThKLocSS.isSimpleOver_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:16:04.700751+00:00
-- url     : https://prove2.me/submissions/aed19a2f-20fd-44ab-a30f-05e8fdf01d02

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_75.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleGlobalProductFormula
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_52.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingArchimedean
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKLocSS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThKLocSS
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {T : Set (Module.End ℂ V)} {N S : Submodule ℂ V}
    (f g : Module.End ℂ V) (hfg : f * g = 1) (hgf : g * f = 1) (hfN : N.map f ≤ N) (hgN : N.map g ≤ N)
    (hfT : ∀ t ∈ T, t * f = f * t) (hgT : ∀ t ∈ T, t * g = g * t) (hS : IsSimpleOver T N S) :
    IsSimpleOver T N (S.map f) := by
  have mfg : ∀ P : Submodule ℂ V, (P.map g).map f = P := fun P => by
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, hfg, Module.End.one_eq_id, Submodule.map_id]
  have mgf : ∀ P : Submodule ℂ V, (P.map f).map g = P := fun P => by
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, hgf, Module.End.one_eq_id, Submodule.map_id]
  have stab : ∀ (h : Module.End ℂ V), (∀ t ∈ T, t * h = h * t) → ∀ P, OpStable T P → OpStable T (P.map h) := by
    rintro h hh P hP t ht _ ⟨x, hx, rfl⟩
    refine ⟨t x, hP t ht x hx, ?_⟩
    change h (t x) = t (h x)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, hh t ht]
  obtain ⟨hlt, hst, hmax⟩ := hS
  have hNS : N ≤ S.map f := by
    calc N = (N.map g).map f := (mfg N).symm
      _ ≤ S.map f := Submodule.map_mono (hgN.trans hlt.le)
  refine ⟨lt_of_le_of_ne hNS fun h => hlt.ne ?_, stab f hfT S hst, fun S' hNS' hS'S hS' => ?_⟩
  · apply le_antisymm hlt.le
    calc S = (S.map f).map g := (mgf S).symm
      _ = N.map g := by rw [← h]
      _ ≤ N := hgN
  · have h1 : N ≤ S'.map g := by
      calc N = (N.map f).map g := (mgf N).symm
        _ ≤ S'.map g := Submodule.map_mono (hfN.trans hNS')
    have h2 : S'.map g ≤ S := by
      calc S'.map g ≤ (S.map f).map g := Submodule.map_mono hS'S
        _ = S := mgf S
    rcases hmax _ h1 h2 (stab g hgT S' hS') with h | h
    · left
      apply le_antisymm _ hNS'
      calc S' = (S'.map g).map f := (mfg S').symm
        _ = N.map f := by rw [h]
        _ ≤ N := hfN
    · right
      calc S' = (S'.map g).map f := (mfg S').symm
        _ = S.map f := by rw [h]
end GlobalTheory.ThKLocSS
