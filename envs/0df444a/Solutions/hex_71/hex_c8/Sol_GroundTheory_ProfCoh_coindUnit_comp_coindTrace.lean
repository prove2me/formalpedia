-- Prove2me | solution 1 for GroundTheory.ProfCoh.coindUnit_comp_coindTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:07:53.641134+00:00
-- url     : https://prove2.me/submissions/c72c879a-3718-4e93-8843-57375d27fcee

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_25.hex_f6.Def_GroundTheory_ProfiniteCohomology_CoinducedModules
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Theorems.hex_0a.hex_8e.Thm_GroundTheory_ProfCoh_coindTrace_hom_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Topology
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (U : Subgroup G)
variable (A : Rep.{u} k G)
variable [U.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
namespace GroundTheory.ProfCoh
theorem _root_.solution : coindUnit U A ≫ coindTrace U A = U.index • 𝟙 A := by
  ext a
  change (coindTrace U A).hom ((coindUnit U A).hom a) = (U.index • 𝟙 A : A ⟶ A).hom a
  rw [coindTrace_hom_apply]
  have h : ∀ c : G ⧸ U, coindTraceTerm U A c ((coindUnit U A).hom a) = a := fun c => by
    induction c using QuotientGroup.induction_on with
    | H x =>
      rw [coindTraceTerm_apply, coindUnit_hom_apply, ← Module.End.mul_apply, ← map_mul]
      simp
  simp only [h, Finset.sum_const, Finset.card_univ]
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Rep.nsmul_hom]
  rfl
end GroundTheory.ProfCoh
