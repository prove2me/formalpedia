-- Prove2me | solution 1 for GroundTheory.ProfCoh.ClassFormationAt.exists_inv_eq_one_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:54.710211+00:00
-- url     : https://prove2.me/submissions/44866032-dd4f-4433-910f-8aed6c8b2cdb

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Theorems.hex_9f.hex_03.Thm_GroundTheory_ProfCoh_QZ_mem_of_nsmul_eq_zero
import Theorems.hex_89.hex_b8.Thm_GroundTheory_ProfCoh_QZ_nsmul_mk_one_div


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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.ProfCoh.ClassFormationAt
variable [CompactSpace G] [TotallyDisconnectedSpace G] {P : Set Nat.Primes}
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : ClassFormationAt P C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
omit [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh.ClassFormationAt
theorem _root_.solution (W : OpenSubgroup G) {n : ℕ} (hn : n ≠ 0)
    (hP : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ P) :
    ∃ x : H2Open C W, F.inv W x = QZ.mk (1 / (n : ℚ)) :=
  (AddMonoidHom.mem_range).1 (QZ.mem_of_nsmul_eq_zero P (F.inv W).range
    (F.primaryComponent_le_range W) n hn hP _ (QZ.nsmul_mk_one_div n))
end GroundTheory.ProfCoh.ClassFormationAt
