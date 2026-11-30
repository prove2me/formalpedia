-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_range_unramifiedInv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:39:10.73313+00:00
-- url     : https://prove2.me/submissions/158e0938-a733-4805-81de-ac7f20e7df53

import Mathlib
import Definitions.hex_45.hex_58.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_IntegerUnitsToUnitsHomApply
import Definitions.hex_57.hex_69.Def_GroundTheory_LocalFields_UnramifiedNorms
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
import Theorems.hex_28.hex_99.Thm_GroundTheory_ProfCoh_h2Valuation_surjective
import Theorems.hex_81.hex_47.Thm_GroundTheory_ProfCoh_unramifiedInv_apply
import Theorems.hex_60.hex_93.Thm_GroundTheory_ProfCoh_forall_mem_zpowers_frob
import Theorems.hex_13.hex_32.Thm_GroundTheory_LocalField_orderOf_frobenius
import Theorems.hex_2d.hex_e9.Thm_GroundTheory_ProfCoh_QZ_exists_eq_nsmul_mk_one_div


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
open CategoryTheory Limits GroundTheory.LocalField ValuativeRel
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsUnramified K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : QZ) :
    x ∈ (unramifiedInv K L).range ↔ Module.finrank K L • x = 0 := by
  have he := IsUnramified.ramificationIndex_eq_one (K := K) (L := L)
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  constructor
  · rintro ⟨y, rfl⟩
    rw [unramifiedInv_apply, ← map_nsmul, ← map_nsmul, ← ofMul_pow, ← orderOf_frobenius K L he,
      pow_orderOf_eq_one, ofMul_one, map_zero, map_zero]
  · intro hx
    obtain ⟨m, rfl⟩ := QZ.exists_eq_nsmul_mk_one_div hn hx
    obtain ⟨y, hy⟩ := h2Valuation_surjective K L ((GroundTheory.GroupCoh.h2IntAddEquiv Gal(L/K)).symm
      (m • GroundTheory.GroupCoh.cyclicChar (frob K L) (forall_mem_zpowers_frob K L)))
    refine ⟨y, ?_⟩
    rw [unramifiedInv_apply, hy, AddEquiv.apply_symm_apply, AddMonoidHom.smul_apply, map_nsmul,
      GroundTheory.GroupCoh.cyclicChar_apply_gen, card_algEquiv_of_unramified K L he]
    rfl
end GroundTheory.ProfCoh
