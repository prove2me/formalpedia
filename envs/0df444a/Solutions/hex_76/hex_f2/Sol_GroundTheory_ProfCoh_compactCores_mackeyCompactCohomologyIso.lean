-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactCores_mackeyCompactCohomologyIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:38.99368+00:00
-- url     : https://prove2.me/submissions/f4af779a-82e9-42fe-90e3-d53c4838bb4b

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs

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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
namespace GroundTheory.ProfCoh
theorem _root_.solution {k : Type u} [CommRing k] (V : OpenSubgroup G)
    (A : Rep.{u} k G) [IsDiscreteRep A] (m : ℕ)
    (w : compactCohomologyRes φ (Rep.coind (V : Subgroup G).subtype (Rep.res (V : Subgroup G).subtype A)) m) :
    (compactCores φ V A m).hom
        ((mackeyCompactCohomologyIso V φ (Rep.res (V : Subgroup G).subtype A) m).hom.hom w) =
      (compactCohomologyResMap φ (coindTrace (V : Subgroup G) A) m).hom w := by
  change (compactCohomologyResMap φ (coindTrace (V : Subgroup G) A) m).hom
    ((mackeyCompactCohomologyIso V φ (Rep.res (V : Subgroup G).subtype A) m).inv.hom
      ((mackeyCompactCohomologyIso V φ (Rep.res (V : Subgroup G).subtype A) m).hom.hom w)) = _
  rw [hom_apply_hom_apply_of_comp_eq
    (mackeyCompactCohomologyIso V φ (Rep.res (V : Subgroup G).subtype A) m).hom_inv_id w]
  rfl
end GroundTheory.ProfCoh
