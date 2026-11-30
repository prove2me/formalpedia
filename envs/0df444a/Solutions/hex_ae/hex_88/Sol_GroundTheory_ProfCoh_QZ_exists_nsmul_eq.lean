-- Prove2me | solution 1 for GroundTheory.ProfCoh.QZ.exists_nsmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:31.361407+00:00
-- url     : https://prove2.me/submissions/d495649a-161c-4356-8e94-01f72610b17a

import Mathlib
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Theorems.hex_66.hex_71.Thm_GroundTheory_ProfCoh_QZ_mk_nsmul
import Theorems.hex_dc.hex_5b.Thm_GroundTheory_ProfCoh_QZ_mk_surjective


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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.ProfCoh.QZ
namespace GroundTheory.ProfCoh.QZ
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) (x : QZ) : ∃ y : QZ, n • y = x := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (toAddCircle x)
  refine ⟨mk (r / n), ?_⟩
  rw [← mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
  change toAddCircle.symm (r : AddCircle (1 : ℚ)) = x
  rw [show ((r : AddCircle (1 : ℚ))) = toAddCircle x from hr]
  exact toAddCircle.symm_apply_apply x
end GroundTheory.ProfCoh.QZ
