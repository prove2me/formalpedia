-- Prove2me | solution 1 for KStar.Schema.span_eq_top_of_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T21:01:50.412158+00:00
-- url     : https://prove2.me/submissions/7dda0ca7-56f5-47e9-964f-8068c6331171

import Mathlib
import Theorems.hex_5b.hex_f0.Thm_P2M_UpperTheory_Reformulated_B_Qj3_burnside_end__28e66b698a6d
import Definitions.hex_a5.hex_36.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BurnsideEnd
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Schema
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
private theorem burnside_end {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Subalgebra K (Module.End K V))
    (hirr : ∀ N : Submodule K V, (∀ f ∈ S, ∀ v ∈ N, f v ∈ N) → N = ⊥ ∨ N = ⊤)
    (f : Module.End K V) : f ∈ S :=
  _root_.P2M_UpperTheory_Reformulated_B_Qj3_burnside_end__28e66b698a6d S hirr f
end KStar.Schema
end

set_option autoImplicit false
open KStar KStar.Schema
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
namespace KStar.Schema
theorem _root_.solution {K : Type*} [Field K] [IsAlgClosed K] (ρ : G →* Matrix n n K)
    (hirr : ∀ N : Submodule K (n → K), (∀ g, ∀ v ∈ N, ρ g *ᵥ v ∈ N) → N = ⊥ ∨ N = ⊤) :
    Submodule.span K (Set.range ρ) = ⊤ := by
  let T : Subalgebra K (Matrix n n K) := Algebra.adjoin K (Set.range ρ)
  have hT : Subalgebra.toSubmodule T = Submodule.span K (Set.range ρ) := by
    apply Algebra.adjoin_eq_span_of_subset
    intro x hx
    have : x ∈ MonoidHom.mrange ρ := by
      refine (Submonoid.closure_le.mpr ?_ : Submonoid.closure (Set.range ρ) ≤ MonoidHom.mrange ρ) hx
      intro y hy
      exact hy
    exact Submodule.subset_span this
  let e : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'
  rw [eq_top_iff, ← hT]
  intro m _
  have h := burnside_end (T.map e.toAlgHom) (fun N hN => hirr N fun g v hv =>
    hN (e (ρ g)) ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩, rfl⟩ v hv) (e m)
  obtain ⟨m', hm', h'⟩ := h
  have : m' = m := e.injective h'
  rw [← this]; exact hm'
end KStar.Schema
