-- Prove2me | solution 1 for GroundTheory.ProfCoh.surjective_tateGlobalToLocal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:38:58.319753+00:00
-- url     : https://prove2.me/submissions/3714d6fc-1048-4e25-bf07-1b020e78dcca

import Mathlib
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion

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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
variable (A : Rep.{u} k G) [IsDiscreteRep A] (Aᵥ : ∀ v, Rep.{u} k (H v))
  [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
  (Aᵣ : ∀ w, Rep.{u} k (F w)) [∀ w, IsDiscreteRep (Aᵣ w)]
  (ar : ∀ w, Rep.res (ψ w).toMonoidHom A ⟶ Aᵣ w)
omit [∀ w, Fintype (F w)]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (hv : ∀ v, Subsingleton (cohomology (Aᵥ v) n)) :
    Function.Surjective (tateGlobalToLocal φ ψ A Aᵥ a Aᵣ ar n).hom ↔
      Function.Surjective (globalToLocal ψ A Aᵣ ar n).hom := by
  constructor
  · intro h z
    obtain ⟨x, hx⟩ := h (0, z)
    exact ⟨x, congrArg Prod.snd hx⟩
  · intro h z
    obtain ⟨x, hx⟩ := h z.2
    exact ⟨x, Prod.ext (funext fun v => Subsingleton.elim _ _) hx⟩
end GroundTheory.ProfCoh
