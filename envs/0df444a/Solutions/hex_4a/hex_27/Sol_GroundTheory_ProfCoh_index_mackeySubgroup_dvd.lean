-- Prove2me | solution 1 for GroundTheory.ProfCoh.index_mackeySubgroup_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:42.488232+00:00
-- url     : https://prove2.me/submissions/05262e24-fcaf-4daa-aa72-439b12b5617f

import Mathlib
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_bd.hex_ce.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Descent
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Definitions.hex_46.hex_9f.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_DescentMaps
import Definitions.hex_de.hex_75.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShaDescent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
  (V : OpenSubgroup G) (A : Rep.{u} k G) [IsDiscreteRep A]
variable [(V : Subgroup G).Normal]
omit [IsTopologicalGroup G] [CompactSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {H : Type u} [Group H] (ψ : H →* G) (x : G) :
    (mackeySubgroup (V : Subgroup G) ψ x).index ∣ (V : Subgroup G).index := by
  rw [mackeySubgroup, Subgroup.index_comap]
  exact Subgroup.relIndex_dvd_index_of_normal _ _
end GroundTheory.ProfCoh
