-- Prove2me | solution 1 for GroundTheory.ProfCoh.tateCompactCochainsResMap_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:31.761488+00:00
-- url     : https://prove2.me/submissions/06ad9c30-e178-47a1-bed2-fdbf81fa1f3b

import Mathlib
import Definitions.hex_76.hex_22.Def_GroundTheory_ProfiniteCohomology_RealPlaces_CupSequence
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_2f.hex_e3.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageDefs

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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
theorem _root_.solution : tateCompactCochainsResMap φ ψ (𝟙 A) = 𝟙 _ := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun (p : (tateGlobalComplex A
      fun w => Rep.res (ψ w).toMonoidHom A).X n × shiftNegOneX (tateLocalComplex
      (fun v => Rep.res (φ v).toMonoidHom A) fun w => Rep.res (ψ w).toMonoidHom A) n) =>
    Prod.ext (Prod.ext rfl ?_) ?_)
  · cases n with
    | zero => rfl
    | succ n => exact Subsingleton.elim _ _
  · cases n with
    | zero => rfl
    | succ n => rfl
end GroundTheory.ProfCoh
