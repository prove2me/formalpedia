-- Prove2me | solution 1 for LateralTheory.E.LeafGlueDimPf.dim_eq_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:41:29.659147+00:00
-- url     : https://prove2.me/submissions/b57bd415-6557-4f35-ba31-3ed6856511aa

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Definitions.hex_0d.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueDimPf
import Theorems.hex_90.hex_e3.Thm_LateralTheory_E_LeafGlueDimPf_dim_le_of_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order TopologicalSpace Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueDimPf
namespace LateralTheory.E.LeafGlueDimPf
theorem _root_.solution {X U V : Type*} [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace V]
    (f : U → X) (g : V → X) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hc : Set.range f ∪ Set.range g = Set.univ) :
    topologicalKrullDim X = max (topologicalKrullDim U) (topologicalKrullDim V) :=
  le_antisymm (dim_le_of_cover f g hf hg hc)
    (max_le hf.isInducing.topologicalKrullDim_le hg.isInducing.topologicalKrullDim_le)
end LateralTheory.E.LeafGlueDimPf
