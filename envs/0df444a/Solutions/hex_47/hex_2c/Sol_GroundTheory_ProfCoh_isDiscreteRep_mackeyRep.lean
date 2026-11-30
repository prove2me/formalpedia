-- Prove2me | solution 1 for GroundTheory.ProfCoh.isDiscreteRep_mackeyRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:39:42.433567+00:00
-- url     : https://prove2.me/submissions/12904e44-c358-4929-b992-d8ffd92a7b24

import Mathlib
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
import Theorems.hex_03.hex_97.Thm_GroundTheory_ProfCoh_continuous_mackeyConj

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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G)
variable (N : Rep.{u} k U)
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  (V : OpenSubgroup G) {ι} (hι : Continuous ι)
include hι
namespace GroundTheory.ProfCoh
theorem _root_.solution (N : Rep.{u} k (V : Subgroup G)) [IsDiscreteRep N] (x : G) :
    IsDiscreteRep (mackeyRep (V : Subgroup G) ι N x) :=
  IsDiscreteRep.res (continuous_mackeyConj V hι x) N
end GroundTheory.ProfCoh
