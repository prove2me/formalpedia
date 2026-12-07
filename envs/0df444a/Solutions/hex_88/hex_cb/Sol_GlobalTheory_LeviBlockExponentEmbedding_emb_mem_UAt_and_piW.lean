-- Prove2me | solution 1 for GlobalTheory.LeviBlockExponentEmbedding.emb_mem_UAt_and_piW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:33:48.968019+00:00
-- url     : https://prove2.me/submissions/274d26f4-2d21-44dc-badb-31797fa38a1c

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_4d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSubgroupUnitaryPointsSupportedAtPla
import Definitions.hex_49.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactElementInStabilizer
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_bb.Thm_GlobalTheory_AdelicU_matHom_proj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7c.hex_89.Thm_GlobalTheory_SmallAtPlace_smul_mat_emb_sub_one
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1c.hex_3b.Thm_GlobalTheory_ThK_SquareIntegrability_toGAd_mat
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviBlockExponentEmbedding
namespace GlobalTheory.LeviBlockExponentEmbedding
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (n : ℕ) (W : Spc F E n) (c : E) (hc : c ≠ 0) (v : Pl F) (t : E →ₐ[F] Fv F v)
    (B₀ g : GL (Fin n) (Fv F v)) (x : GLoc σ (c • W.J.map σ) v), IsCompAt σ (c • W.J.map σ) t B₀ g x →
    (toGAd hσ W.J hc).symm (emb σ (c • W.J.map σ) v x) ∈ UAt σ W (evFin F v) ∧
      (mat ((toGAd hσ W.J hc).symm (emb σ (c • W.J.map σ) v x))).map (piW t) = (B₀ * g * B₀⁻¹).1 := by
  intro F E _ _ _ _ _ σ hσ n W c hc v t B₀ g x hx
  have hm : mat ((toGAd hσ W.J hc).symm (emb σ (c • W.J.map σ) v x)) =
      (HA.mat (AF F) σ (c • W.J.map σ) (emb σ (c • W.J.map σ) v x)).1 := by
    have h := toGAd_mat hσ W.J hc ((toGAd hσ W.J hc).symm (emb σ (c • W.J.map σ) v x))
    rw [MulEquiv.apply_symm_apply] at h
    exact (congrArg Units.val h).symm
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [hm]
    exact GlobalTheory.SmallAtPlace.smul_mat_emb_sub_one σ (c • W.J.map σ) v x hu
  · have hx' : (matHom _ σ _ x).1.map (splitProj t) = (B₀ * g * B₀⁻¹).1 := hx
    rw [hm, ← hx']
    have hp := matHom_proj σ (c • W.J.map σ) v (emb σ (c • W.J.map σ) v x)
    rw [proj_emb_self] at hp
    rw [hp]
    ext r s
    rfl
end GlobalTheory.LeviBlockExponentEmbedding
