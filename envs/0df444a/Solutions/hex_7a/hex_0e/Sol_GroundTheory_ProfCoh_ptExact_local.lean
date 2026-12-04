-- Prove2me | solution 1 for GroundTheory.ProfCoh.ptExact_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:47:12.914554+00:00
-- url     : https://prove2.me/submissions/f6395ae8-e690-40bc-b524-37da7232d9a2

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Theorems.hex_e5.hex_8a.Thm_GroundTheory_ProfCoh_compactCohomology_exact_local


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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M]
namespace GroundTheory.ProfCoh
theorem _root_.solution (r : ℕ) :
    Function.Exact (ptGlobalToLocal φ M r).hom (ptLocalToCompact φ M r).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (compactCohomology_exact_local φ M _ (fun _ => 𝟙 _) r)
end GroundTheory.ProfCoh
