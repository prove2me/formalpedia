-- Prove2me | solution 1 for GlobalTheory.ThK.IsoCoset.rat_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:53:58.253435+00:00
-- url     : https://prove2.me/submissions/518fe7f6-e8f6-4a01-8efc-0c0aa5fc65a0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCosetParametrization
import Theorems.hex_f6.hex_ae.Thm_GlobalTheory_ThK_IsoCoset_incl_inj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IsoCoset
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
omit [NumberField E]
namespace GlobalTheory.ThK.IsoCoset
theorem _root_.solution {δ : UA σ J} (hδ : δ ∈ ratU σ J) (x : Fin n → E) :
    ∃ y : Fin n → E, mat δ *ᵥ incV F x = incV F y ∧ form σ J y y = form σ J x x := by
  obtain ⟨A, hA⟩ := Subgroup.mem_subgroupOf.1 hδ
  have hm : mat δ = (A : Matrix (Fin n) (Fin n) E).map (inclR (F := F) (AF F)) := by
    unfold mat; rw [← hA]; rfl
  have hU : (mat δ)ᵀ * incM F J * (mat δ).map (cA σ) = incM F J := δ.2
  have hE : (A : Matrix (Fin n) (Fin n) E)ᵀ * J * (A : Matrix (Fin n) (Fin n) E).map σ = J := by
    apply Matrix.map_injective (incl_inj (F := F) (E := E))
    show _ = incM F J
    rw [← hU, hm]
    show ((A : Matrix (Fin n) (Fin n) E)ᵀ * J * (A : Matrix (Fin n) (Fin n) E).map σ).map (inclR (F := F) (AF F)) = _
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1
  refine ⟨(A : Matrix (Fin n) (Fin n) E) *ᵥ x, ?_, ?_⟩
  · funext i
    rw [hm]
    exact (RingHom.map_mulVec (inclR (F := F) (AF F)) (A : Matrix (Fin n) (Fin n) E) x i).symm
  · have h1 : (fun i => σ (((A : Matrix (Fin n) (Fin n) E) *ᵥ x) i)) =
        (A : Matrix (Fin n) (Fin n) E).map σ *ᵥ fun i => σ (x i) :=
      funext fun i => RingHom.map_mulVec (σ : E →+* E) (A : Matrix (Fin n) (Fin n) E) x i
    unfold form
    rw [h1]
    conv_rhs => rw [← hE]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
      Matrix.vecMul_transpose]
end GlobalTheory.ThK.IsoCoset
