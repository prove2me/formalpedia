-- Prove2me | solution 1 for GroundTheory.ProfCoh.subsingleton_compactCohomologyRes_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:33.359819+00:00
-- url     : https://prove2.me/submissions/6e259f5c-9b03-465f-84d3-76eecb69b12e

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Theorems.hex_87.hex_02.Thm_GroundTheory_ProfCoh_injective_cohomologyMapAlong_zero
import Theorems.hex_71.hex_49.Thm_GroundTheory_ProfCoh_mono_compactToGlobal_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
namespace GroundTheory.ProfCoh
theorem _root_.solution [Nonempty ι] (A : Rep.{u} k G) [IsDiscreteRep A] :
    Subsingleton (compactCohomologyRes φ A 0) := by
  obtain ⟨v⟩ := ‹Nonempty ι›
  have hinj : Function.Injective (compactToGlobal φ A (fun v => Rep.res (φ v).toMonoidHom A)
      (fun _ => 𝟙 _) 0).hom :=
    (ModuleCat.mono_iff_injective _).1 (mono_compactToGlobal_zero φ A _ _)
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ x : compactCohomologyRes φ A 0, x = 0 by rw [h a, h b]
  intro x
  apply hinj
  rw [map_zero]
  apply injective_cohomologyMapAlong_zero (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) A
  rw [map_zero]
  exact congrFun (ConcreteCategory.congr_hom
    (compactToGlobal_globalToLocal φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _) 0) x) v
end GroundTheory.ProfCoh
