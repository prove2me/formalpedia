-- Prove2me | solution 1 for GlobalTheory.ThKSocFin.isSimpleOver_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:22:21.084467+00:00
-- url     : https://prove2.me/submissions/dcba6456-d41a-4fba-b7e0-212fce469cae

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_6a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponents
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_fd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingGlobal
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKSocFin
open GlobalTheory.ThKLocSS
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.ThKSocFin
theorem _root_.solution {T : Set (Module.End ℂ V)} {N S : Submodule ℂ V} (f g : Module.End ℂ V)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (hfN : ∀ x ∈ N, f x ∈ N) (hgN : ∀ x ∈ N, g x ∈ N)
    (hf : ∀ t ∈ T, ∀ x, t (f x) = f (t x)) (hg : ∀ t ∈ T, ∀ x, t (g x) = g (t x)) (hS : IsSimpleOver T N S) :
    IsSimpleOver T N (S.map f) := by
  obtain ⟨hlt, hst, hmin⟩ := hS
  have hNf : N ≤ S.map f := fun x hx => ⟨g x, hlt.le (hgN x hx), hfg x⟩
  refine ⟨lt_of_le_of_ne hNf fun heq => ?_, ?_, ?_⟩
  · have hSN : S ≤ N := by
      intro y hy
      have hy' : f y ∈ N := heq ▸ ⟨y, hy, rfl⟩
      rw [← hgf y]; exact hgN _ hy'
    exact hlt.ne (le_antisymm hlt.le hSN)
  · rintro t ht _ ⟨y, hy, rfl⟩
    exact ⟨t y, hst t ht y hy, (hf t ht y).symm⟩
  · intro S' hNS' hS'S hst'
    have h1 : N ≤ S'.map g := fun x hx => ⟨f x, hNS' (hfN x hx), hgf x⟩
    have h2 : S'.map g ≤ S := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hS'S hz
      rw [hgf]; exact hy
    have h3 : OpStable T (S'.map g) := by
      rintro t ht _ ⟨z, hz, rfl⟩
      exact ⟨t z, hst' t ht z hz, (hg t ht z).symm⟩
    rcases hmin _ h1 h2 h3 with e | e
    · left
      refine le_antisymm ?_ hNS'
      intro x hx
      rw [← hfg x]
      apply hfN
      rw [← e]
      exact ⟨x, hx, rfl⟩
    · right
      refine le_antisymm hS'S ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [← e] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [hfg]; exact hz
end GlobalTheory.ThKSocFin
