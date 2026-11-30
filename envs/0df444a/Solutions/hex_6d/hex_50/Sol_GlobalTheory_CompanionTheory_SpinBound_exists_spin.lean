-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SpinBound.exists_spin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:17:22.462158+00:00
-- url     : https://prove2.me/submissions/922e1664-d413-4cc6-9542-53e2eec08dd9

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
import Definitions.hex_50.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaReal
import Theorems.hex_14.hex_00.Thm_GlobalTheory_CompanionTheory_SpinBound_nsq_dot
import Theorems.hex_eb.hex_11.Thm_GlobalTheory_CompanionTheory_RealMult_Short_d_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpinBound
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot)
open GlobalTheory.CompanionTheory.RealMult.Short
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SpinBound
theorem _root_.solution (ν : Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), spinSq ν = dot (ν - rhoV n + rhoV n ∘ π) (ν - rhoV n + rhoV n ∘ π) := by
  refine ⟨(Tuple.sort (fun a => -(ν - rhoV n) a))⁻¹, ?_⟩
  set τ := Tuple.sort (fun a => -(ν - rhoV n) a) with hτ
  have e : domC (ν - rhoV n) + rhoV n = (ν - rhoV n + rhoV n ∘ (τ⁻¹ : Equiv.Perm (Fin n))) ∘ τ := by
    funext a
    show (ν - rhoV n) (τ a) + rhoV n a = (ν - rhoV n) (τ a) + rhoV n (τ⁻¹ (τ a))
    rw [show τ⁻¹ (τ a) = a from τ.symm_apply_apply a]
  unfold spinSq
  rw [e, nsq_dot]
  exact d_perm _ _ τ
end GlobalTheory.CompanionTheory.SpinBound
