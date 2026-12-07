-- Prove2me | solution 1 for GlobalTheory.TateConvBasis.norm_le_evI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:33.189725+00:00
-- url     : https://prove2.me/submissions/6b87f131-33da-443f-ba97-08e69a0fc25f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_e9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSupportSchwartzDecay
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TateConvBasis
namespace GlobalTheory.TateConvBasis
theorem _root_.solution {F : Type} [Field F] [NumberField F] (c : AF F) (v : InfinitePlace F) :
    ‖evInf F v c‖ ≤ ‖evI F c‖ := by
  change ‖c.1 v‖ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace F c.1‖
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply, Prod.norm_def]
  rcases v.isReal_or_isComplex with hv | hv
  · refine le_trans ?_ (le_max_left _ _)
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm (fun (w : {w : InfinitePlace F // w.IsReal}) =>
      InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (c.1 w)) ⟨v, hv⟩)
    exact ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero (map_zero _) _).symm
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm (fun (w : {w : InfinitePlace F // w.IsComplex}) =>
      InfinitePlace.Completion.extensionEmbedding w.1 (c.1 w)) ⟨v, hv⟩)
    exact ((InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _).symm
end GlobalTheory.TateConvBasis
