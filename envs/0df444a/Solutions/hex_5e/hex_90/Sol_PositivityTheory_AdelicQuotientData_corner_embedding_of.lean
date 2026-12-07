-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.corner_embedding_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:48:18.592896+00:00
-- url     : https://prove2.me/submissions/7e4e6f28-ac54-444a-99c1-b8669834d3c9

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
import Theorems.hex_b1.hex_c6.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_isEmb_embGL
import Theorems.hex_04.hex_f8.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_map_emb
import Theorems.hex_90.hex_cd.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_cornerGL_emb
import Theorems.hex_15.hex_b7.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_blk_emb
import Theorems.hex_93.hex_56.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_det_emb
import Theorems.hex_55.hex_f6.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_surj_emb
import Theorems.hex_12.hex_d5.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_continuous_emb
import Theorems.hex_2a.hex_82.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_closedEmb_emb
import Theorems.hex_6f.hex_75.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_unip_emb
import Theorems.hex_cb.hex_ba.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_int_emb
import Theorems.hex_b2.hex_0a.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_torus_emb
import Theorems.hex_a7.hex_38.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_uu_emb
import Theorems.hex_85.hex_2e.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_psN_emb
import Theorems.hex_54.hex_1a.Thm_GlobalTheory_FockCompare_RealChart_continuous_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
namespace PositivityTheory.AdelicQuotientData
theorem _root_.solution : jumpWindows.G0 → CornerEmbedding := by
  intro _ E _ _ _ m k hkm
  refine ⟨fun R _ => ⟨CornerEmbeddingGL.embGL hkm, CornerEmbeddingGL.isEmb_embGL hkm⟩, fun ι hι => ?_⟩
  have hce := CornerEmbeddingGL.closedEmb_emb hkm hι
  refine ⟨CornerEmbeddingGL.continuous_emb hι, CornerEmbeddingGL.blk_emb hι, CornerEmbeddingGL.surj_emb hkm hι, fun g => ?_, fun U hU => ?_,
    fun C hC => hce.isCompact_preimage hC, fun ιE hE γ => (CornerEmbeddingGL.map_emb _ hE hι γ).symm, fun w ιw hw => ?_,
    fun κ hκ => ?_, CornerEmbeddingGL.uu_emb hkm hι, fun ψ n => CornerEmbeddingGL.psN_emb hkm hι ψ n⟩
  · unfold Dt
    rw [CornerEmbeddingGL.det_emb hkm hι]
  · rw [hce.isInducing.nhds_eq_comap 1, map_one, Filter.mem_comap] at hU
    obtain ⟨t, ht, hsub⟩ := hU
    exact ⟨t, ht, fun g hg => hsub hg⟩
  · refine ⟨fun x => ?_, fun g => CornerEmbeddingGL.map_emb _ hι hw g, fun n hn => CornerEmbeddingGL.unip_emb hw n hn,
      fun κ hκ => CornerEmbeddingGL.int_emb hw κ hκ, fun l => CornerEmbeddingGL.torus_emb hw l⟩
    change ι (cornerGL k (sFin E) (cornerGL k (sLoc E w) x)) = cornerGL m (sFin E) (cornerGL m (sLoc E w) (ιw x))
    rw [CornerEmbeddingGL.cornerGL_emb (sFin E) (CornerEmbeddingGL.isEmb_embGL hkm) hι, CornerEmbeddingGL.cornerGL_emb (sLoc E w) hw (CornerEmbeddingGL.isEmb_embGL hkm)]
  · change GeneralLinearGroup.map (pInf E) (ι κ) = 1
    rw [CornerEmbeddingGL.map_emb (pInf E) hι (CornerEmbeddingGL.isEmb_embGL hkm) κ, show GeneralLinearGroup.map (pInf E) κ = 1 from hκ, map_one]
end PositivityTheory.AdelicQuotientData
