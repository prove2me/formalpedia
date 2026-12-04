-- Prove2me | solution 1 for Formalism.IndefR.PHeisFC.continuous_eM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:49:34.105901+00:00
-- url     : https://prove2.me/submissions/708a8f09-6156-4ea8-82d4-2efc455edcb2

import Definitions.hex_9b.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_IsWeilDatum
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_84.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompactAdele
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Theorems.hex_da.hex_ae.Thm_Formalism_IndefR_PHeisFC_eM_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory IsDedekindDomain NumberField Topology
open scoped RestrictedProduct Classical
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable (F : Type) [Field F] [NumberField F]
namespace Formalism.IndefR.PHeisFC
theorem _root_.solution : Continuous (eM F) := by
  have h : ∀ x : InfiniteAdeleRing F, eM F x = ((fun v : {w : InfinitePlace F // w.IsReal} =>
        InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2 (x v.1)),
      fun v : {w : InfinitePlace F // w.IsComplex} => InfinitePlace.Completion.extensionEmbedding v.1 (x v.1)) :=
    eM_apply F
  refine Continuous.congr ?_ (fun x => (h x).symm)
  first | apply Continuous.prodMk | apply Continuous.prod_mk
  · exact continuous_pi fun v =>
      (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp (continuous_apply v.1)
  · exact continuous_pi fun v =>
      (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp (continuous_apply v.1)
end Formalism.IndefR.PHeisFC
