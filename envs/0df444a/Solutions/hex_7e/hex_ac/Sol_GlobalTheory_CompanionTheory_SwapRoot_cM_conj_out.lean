-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapRoot.cM_conj_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:39:50.142832+00:00
-- url     : https://prove2.me/submissions/b84986b8-f073-4e24-aea7-ccf8a17ddf41

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Theorems.hex_b8.hex_40.Thm_GlobalTheory_CompanionTheory_SwapRoot_cM_conj_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SwapRoot
theorem _root_.solution {c : Fin 2 → Fin n} (P : Matrix (Fin 2) (Fin 2) L) {b d : Fin n}
    (h : (∀ p, b ≠ c p) ∨ ∀ p, d ≠ c p) : (cM L c * P * (cM L c)ᵀ) b d = 0 := by
  rw [cM_conj_apply]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => if_neg ?_
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · exact h p h1
  · exact h r h2
end GlobalTheory.CompanionTheory.SwapRoot
