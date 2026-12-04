-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.isCompact_restricted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:21:42.3821+00:00
-- url     : https://prove2.me/submissions/786b5497-93d8-4f65-8df6-eecae9353854

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
open AutomorphicForm
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution {ι : Type*} {R : ι → Type*} [∀ i, TopologicalSpace (R i)] {A : ∀ i, Set (R i)}
    (C : ∀ i, Set (R i)) (hC : ∀ i, IsCompact (C i)) (hT : ∀ᶠ i in Filter.cofinite, C i ⊆ A i) :
    IsCompact {x : RestrictedProduct R A Filter.cofinite | ∀ i, x i ∈ C i} := by
  set S : Set ι := {i | C i ⊆ A i}
  have hS : (Filter.cofinite : Filter ι) ≤ Filter.principal S := Filter.le_principal_iff.2 hT
  have hM : IsCompact {x : RestrictedProduct R A (Filter.principal S) | ∀ i, x i ∈ C i} := by
    rw [RestrictedProduct.isEmbedding_coe_of_principal.isCompact_iff]
    convert isCompact_univ_pi hC using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ i _
      exact hx i
    · intro hy
      exact ⟨⟨y, Filter.eventually_principal.2 fun i hi => hi (hy i (Set.mem_univ i))⟩, fun i => hy i (Set.mem_univ i), rfl⟩
  convert hM.image (RestrictedProduct.continuous_inclusion hS) using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, Filter.eventually_principal.2 fun i hi => hi (hx i)⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact hy i
end GlobalTheory.CompanionTheory.HtKernel
