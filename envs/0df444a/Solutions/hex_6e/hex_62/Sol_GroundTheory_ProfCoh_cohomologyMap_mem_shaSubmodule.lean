-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMap_mem_shaSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:26:16.287328+00:00
-- url     : https://prove2.me/submissions/81bf0e54-8042-449b-959d-5da5158484b6

import Mathlib
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_bd.hex_ce.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Descent
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Definitions.hex_46.hex_9f.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_DescentMaps
import Definitions.hex_de.hex_75.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShaDescent
import Theorems.hex_13.hex_e4.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp_apply_of_eq
import Theorems.hex_26.hex_c7.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_eq_cohomologyMap
import Theorems.hex_68.hex_28.Thm_GroundTheory_ProfCoh_cohomologyMap_cohomologyMapAlong_apply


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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
namespace GroundTheory.ProfCoh
theorem _root_.solution {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] (f : A ⟶ B)
    {n : ℕ} {x : cohomology A n} (hx : x ∈ shaSubmodule φ A n) :
    (cohomologyMap f n).hom x ∈ shaSubmodule φ B n := by
  intro v
  have e1 := cohomologyMapAlong_comp_apply_of_eq (φ v).toMonoidHom (continuous_toMonoidHom (φ v))
    (MonoidHom.id G) continuous_id (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (fun _ => rfl)
    f (𝟙 _) ((Rep.resFunctor (φ v).toMonoidHom).map f) (fun _ => rfl) n x
  rw [cohomologyMapAlong_id_eq_cohomologyMap] at e1
  have e2 := cohomologyMap_cohomologyMapAlong_apply (φ v).toMonoidHom (continuous_toMonoidHom (φ v))
    (𝟙 _) ((Rep.resFunctor (φ v).toMonoidHom).map f) n x
  rw [Category.id_comp] at e2
  rw [e1, ← e2, hx v, map_zero]
end GroundTheory.ProfCoh
