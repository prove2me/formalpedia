-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactDualityMap_cohomologyMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:53:31.318699+00:00
-- url     : https://prove2.me/submissions/34ececc0-c4c0-4399-8d3d-a5908cf22580

import Mathlib
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Theorems.hex_67.hex_c5.Thm_GroundTheory_ProfCoh_compactCupRes_compactCohomologyResMap
import Theorems.hex_e1.hex_a2.Thm_GroundTheory_ProfCoh_tensorHom_dualEvalPairing
import Theorems.hex_b8.hex_6a.Thm_GroundTheory_ProfCoh_compactDualityMap_apply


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
open CategoryTheory MonoidalCategory Limits GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G) (D : Rep.{u} k G) [IsDiscreteRep D]
  {n m r s : ℕ} (h : r + s = m) (t : compactCohomologyRes φ D m →+ ZMod n)
namespace GroundTheory.ProfCoh
theorem _root_.solution {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    [IsDiscreteRep (dualRep D A)] [IsDiscreteRep (dualRep D B)] (f : A ⟶ B)
    (x : cohomology A r) (y : compactCohomologyRes φ (dualRep D B) s) :
    compactDualityMap φ D h t B ((cohomologyMap f r).hom x) y =
      compactDualityMap φ D h t A x ((compactCohomologyResMap φ (dualMap D f) s).hom y) := by
  rw [compactDualityMap_apply, compactDualityMap_apply,
    compactCupRes_compactCohomologyResMap φ (dualEvalPairing D A) (dualEvalPairing D B)
      (dualMap D f) f (tensorHom_dualEvalPairing D f)]
end GroundTheory.ProfCoh
