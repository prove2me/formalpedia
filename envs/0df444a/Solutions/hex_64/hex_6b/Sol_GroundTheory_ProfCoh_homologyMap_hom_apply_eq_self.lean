-- Prove2me | solution 1 for GroundTheory.ProfCoh.homologyMap_hom_apply_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:45:36.187173+00:00
-- url     : https://prove2.me/submissions/509d3abd-afd1-4e02-aba7-ea073a02abbf

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
import Theorems.hex_f3.hex_13.Thm_P2M_GroundTheory_ProfCoh_homology__eq_of_iCycles_sub_eq_d_024570835a4b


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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k : Type u} [CommRing k]
namespace GroundTheory.ProfCoh
theorem _root_.solution {P : CochainComplex (ModuleCat.{u} k) ℕ} (F : P ⟶ P) (m : ℕ)
    (h : ∀ z : P.cycles (m + 1), ∃ c : P.X m,
      (F.f (m + 1)).hom ((P.iCycles (m + 1)).hom z) - (P.iCycles (m + 1)).hom z = (P.d m (m + 1)).hom c)
    (y : P.homology (m + 1)) : (HomologicalComplex.homologyMap F (m + 1)).hom y = y := by
  obtain ⟨z, rfl⟩ := homologyπ_hom_surjective P (m + 1) y
  rw [homologyMap_homologyπ_apply]
  obtain ⟨c, hc⟩ := h z
  exact homologyπ_eq_of_iCycles_sub_eq_d P _ _ c (by rw [iCycles_cyclesMap_apply]; exact hc)
end GroundTheory.ProfCoh
