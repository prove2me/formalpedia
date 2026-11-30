-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.ev_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:33:55.302152+00:00
-- url     : https://prove2.me/submissions/7a367584-a087-484e-ac06-2d901615255b

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
open Filter Topology
namespace GlobalTheory.CompanionTheory.DomGLVal
theorem _root_.solution {ι X : Type} [Finite ι] [TopologicalSpace X] (a : ι → X) (S : ℕ → X → Set X)
    (h : ∀ x, ∀ A ∈ 𝓝 x, ∀ᶠ m in atTop, S m x ⊆ A) (A : Set (ι → X)) (hA : A ∈ 𝓝 a) :
    ∀ᶠ m in atTop, {b : ι → X | ∀ i, b i ∈ S m (a i)} ⊆ A := by
  rw [nhds_pi, Filter.mem_pi] at hA
  obtain ⟨I, hI, t, ht, hsub⟩ := hA
  have : ∀ᶠ m in atTop, ∀ i, S m (a i) ⊆ t i :=
    eventually_all.2 fun i => h _ _ (ht i)
  filter_upwards [this] with m hm b hb
  exact hsub fun i _ => hm i (hb i)
end GlobalTheory.CompanionTheory.DomGLVal
