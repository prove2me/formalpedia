-- Prove2me | solution 1 for GlobalTheory.StabNormal.dot_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:52:04.740229+00:00
-- url     : https://prove2.me/submissions/a93bb905-a12f-46af-9c5d-14ff7aba9f78

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_33.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentNormalizerRational
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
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
noncomputable section
open GlobalTheory GlobalTheory.StabNormal
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.StabNormal
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) (x : Fin n → AE F E) (hx : mat g *ᵥ x = x)
    (v : Fin n → AE F E) :
    (mat g *ᵥ v) ⬝ᵥ (incM F J *ᵥ fun i => cA σ (x i)) = v ⬝ᵥ (incM F J *ᵥ fun i => cA σ (x i)) := by
  have hu : (mat g)ᵀ * incM F J * (mat g).map (cA σ) = incM F J := g.2
  have hxs : (mat g).map (cA σ) *ᵥ (fun i => cA σ (x i)) = fun i => cA σ (x i) := by
    funext i
    have := RingHom.map_mulVec (cA σ).toRingHom (mat g) x i
    rw [hx] at this
    exact this.symm
  calc (mat g *ᵥ v) ⬝ᵥ (incM F J *ᵥ fun i => cA σ (x i))
      = (v ᵥ* (mat g)ᵀ) ⬝ᵥ (incM F J *ᵥ fun i => cA σ (x i)) := by rw [vecMul_transpose]
    _ = v ⬝ᵥ ((mat g)ᵀ *ᵥ (incM F J *ᵥ fun i => cA σ (x i))) := (dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ (incM F J *ᵥ fun i => cA σ (x i)) := by
        congr 1
        conv_lhs => rw [← hxs]
        rw [mulVec_mulVec, mulVec_mulVec, hu]
end GlobalTheory.StabNormal
