-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.ev_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:11:28.060376+00:00
-- url     : https://prove2.me/submissions/dc8b6759-a3b9-49a1-8a19-b4dd839bc485

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Theorems.hex_a0.hex_4c.Thm_GlobalTheory_CompanionTheory_DomGLVal_ev_ball
import Theorems.hex_62.hex_16.Thm_GlobalTheory_CompanionTheory_DomGLVal_ev_pi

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
theorem _root_.solution (A : Set (Matrix (Fin n) (Fin n) L)) (hA : A ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) L)) :
    ∀ᶠ m : ℕ in atTop, ∀ M : Matrix (Fin n) (Fin n) L,
      (∀ a b, Valued.v (M a b - (1 : Matrix (Fin n) (Fin n) L) a b) ≤ cc ^ m) → M ∈ A := by
  have := ev_pi (ι := Fin n) (X := Fin n → L) (1 : Matrix (Fin n) (Fin n) L)
    (fun m r => {b : Fin n → L | ∀ j, b j ∈ {y : L | Valued.v (y - r j) ≤ cc ^ m}})
    (fun r => ev_pi r (fun m x => {y : L | Valued.v (y - x) ≤ cc ^ m}) ev_ball) A hA
  filter_upwards [this] with m hm M hM
  exact hm fun a b => hM a b
end GlobalTheory.CompanionTheory.DomGLVal
