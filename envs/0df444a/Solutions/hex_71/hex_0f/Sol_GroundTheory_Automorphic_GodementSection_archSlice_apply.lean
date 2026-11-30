-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.archSlice_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:46.410538+00:00
-- url     : https://prove2.me/submissions/39e2df50-c613-4a89-a512-3141649da8c3

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Theorems.hex_11.hex_3b.Thm_GroundTheory_Automorphic_GodementSection_archSliceMap_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (φ : 𝓢(Fin 2 → mixedSpace K, ℂ)) (g : GL (Fin 2) (InfiniteAdeleRing K))
    (a : InfiniteAdeleRing K) :
    archSlice φ g (homeomorphMixedSpace K a) =
      φ (infVec (![0, a] ᵥ* (g : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)))) := by
  rw [archSlice, SchwartzMap.compCLM_apply, Function.comp_apply, archSliceMap_apply]
end GroundTheory.Automorphic.GodementSection
