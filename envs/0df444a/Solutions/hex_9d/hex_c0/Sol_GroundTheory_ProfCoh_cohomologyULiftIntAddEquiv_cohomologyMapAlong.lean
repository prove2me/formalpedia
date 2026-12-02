-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyULiftIntAddEquiv_cohomologyMapAlong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:08:45.498701+00:00
-- url     : https://prove2.me/submissions/887a2d7b-df59-4149-abb5-5de865c902b9

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_IntScalars
import Definitions.hex_f5.hex_fd.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge
import Theorems.hex_c8.hex_3e.Thm_P2M_GroundTheory_ProfCoh_cohomologyULiftIntAddEquiv_cohomology__1319aa66bd20
import Theorems.hex_eb.hex_62.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesULiftInt_b48071c25e42
import Theorems.hex_d4.hex_89.Thm_P2M_GroundTheory_ProfCoh_cohomologyULiftIntAddEquiv_cohomology___d46316e81c10
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_e6.hex_24.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesMapAlong_ec1d894bd64c
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


attribute [local simp] GroundTheory.ProfCoh.cochainOf_cocycleι_cocyclesULiftInt

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {B : Rep.{0} (ULift.{0} ℤ) H} [IsDiscreteRep B] (φ : H →* G)
    (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)
    (f' : Rep.res φ (uliftIntToIntRep A) ⟶ uliftIntToIntRep B) (hf : ∀ a, f'.hom a = f.hom a)
    (n : ℕ) (x : cohomology A n) :
    cohomologyULiftIntAddEquiv B n (cohomologyMapAlong φ hφ f n x) =
      cohomologyMapAlong φ hφ f' n (cohomologyULiftIntAddEquiv A n x) := by
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective A n x
  have map_on_cocycles {R : Type} [CommRing R]
      {X : Rep.{0} R G} [IsDiscreteRep X] {Y : Rep.{0} R H} [IsDiscreteRep Y]
      (u : Rep.res φ X ⟶ Y) (w : _root_.GroundTheory.ProfCoh.cocycles X n) :
      _root_.GroundTheory.ProfCoh.cohomologyMapAlong φ hφ u n
        (_root_.GroundTheory.ProfCoh.cohomologyπ X n w) =
      _root_.GroundTheory.ProfCoh.cohomologyπ Y n
        (_root_.GroundTheory.ProfCoh.cocyclesMapAlong φ hφ u n w) := by
    have naturality :
        _root_.GroundTheory.ProfCoh.cohomologyπ X n ≫
          _root_.GroundTheory.ProfCoh.cohomologyMapAlong φ hφ u n =
        _root_.GroundTheory.ProfCoh.cocyclesMapAlong φ hφ u n ≫
          _root_.GroundTheory.ProfCoh.cohomologyπ Y n := by
      simp [_root_.GroundTheory.ProfCoh.cohomologyMapAlong,
        _root_.GroundTheory.ProfCoh.cocyclesMapAlong,
        _root_.GroundTheory.ProfCoh.cohomologyπ,
        _root_.GroundTheory.ProfCoh.cohomology]
    exact ConcreteCategory.congr_hom naturality w
  rw [map_on_cocycles f z, cohomologyULiftIntAddEquiv_cohomologyπ' A z, map_on_cocycles f']
  refine cohomologyULiftIntAddEquiv_cohomologyπ B _ _ ?_
  rw [cochainOf_cocycleι_cocyclesMapAlong, cochainOf_cocycleι_cocyclesMapAlong]
  funext v
  rw [cochainOf_cocycleι_cocyclesULiftInt]
  exact hf _
end GroundTheory.ProfCoh
