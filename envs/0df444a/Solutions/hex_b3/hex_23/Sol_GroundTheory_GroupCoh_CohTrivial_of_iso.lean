-- Prove2me | solution 1 for GroundTheory.GroupCoh.CohTrivial.of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T03:58:32.202522+00:00
-- url     : https://prove2.me/submissions/82216dfa-475b-4ef1-a878-c1a6664a82b5

import Mathlib
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
import Definitions.hex_74.hex_a5.Def_GroundTheory_TateCohomology_InducedNorm
import Definitions.hex_40.hex_2f.Def_GroundTheory_TateCohomology_CoindOne
import Definitions.hex_39.hex_78.Def_GroundTheory_TateCohomology_UniquelyDivisible
import Definitions.hex_7c.hex_c6.Def_GroundTheory_TateCohomology_CohTrivialBasic
import Theorems.hex_a1.hex_f9.Thm_GroundTheory_GroupCoh_CohTrivial_of_retract
import Theorems.hex_c9.hex_41.Thm_GroundTheory_GroupCoh_TateAcyclic_of_retract


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [CommRing k] [Group G]
namespace GroundTheory.GroupCoh
namespace CohTrivial
theorem _root_.solution {M N : Rep.{u} k G} (e : M ≅ N) (hN : CohTrivial N) : CohTrivial M :=
  hN.of_retract e.hom e.inv e.hom_inv_id
end CohTrivial
end GroundTheory.GroupCoh
