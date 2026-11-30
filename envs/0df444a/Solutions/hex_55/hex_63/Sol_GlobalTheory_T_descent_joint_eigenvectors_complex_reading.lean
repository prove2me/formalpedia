-- Prove2me | solution 1 for GlobalTheory.T.descent_joint_eigenvectors_complex_reading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:22:36.207945+00:00
-- url     : https://prove2.me/submissions/8f255386-7c11-4824-a6e6-27e1f056c9a9

import Mathlib
import Definitions.hex_b5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DescentJointEigenvectorsComplexReading
import Mathlib
import Definitions.hex_e3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DescentJointEigenvectorsComplexReadingStatement
import Theorems.hex_48.hex_8a.Thm_GlobalTheory_descent_joint_eigen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K V W ι κ : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W] (f : K →+* ℂ) (e : V →ₛₗ[f] W) (G : Submodule K V), (∀ v ∈ G, e v = 0 → v = 0) → ∀ (T : κ → Module.End K V) (T' : κ → Module.End ℂ W) (I : Set κ), (∀ k ∈ I, ∀ v, e (T k v) = T' k (e v)) → ∀ (Part : ι → Submodule ℂ W) (s : Set ι) (lam : ι → κ → K), (∀ σ ∈ s, ∀ k ∈ I, ∀ w ∈ Part σ, T' k w = f (lam σ k) • w) → (∀ v, e v ∈ ⨆ σ ∈ s, Part σ → v ∈ G) → ∀ v, e v ∈ ⨆ σ ∈ s, Part σ → v ∈ ⨆ σ ∈ s, G ⊓ ⨅ k ∈ I, Module.End.eigenspace (T k) (lam σ k) := by
  first | exact @GlobalTheory.descent_joint_eigen | exact GlobalTheory.descent_joint_eigen | (intros; apply GlobalTheory.descent_joint_eigen <;> assumption)
end _root_.GlobalTheory.T
