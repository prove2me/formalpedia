-- Prove2me | solution 1 for GlobalTheory.T.unitary_jacquet_eigenvector_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:32:10.608315+00:00
-- url     : https://prove2.me/submissions/6d25e2b6-0a47-4442-b9f0-e4e3243c4f45

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetEigenvectorExists
import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_33.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetEigenvectorExistsStatement
import Theorems.hex_e5.hex_07.Thm_GlobalTheory_CompanionTheory_EigTorus_eigU_complete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GU σ n) V), IsUnramInv ϖ σ q → IsAdmissible ρ → ∀ y : V, y ∉ jacU ρ → (∀ k ∈ KU σ n, IsDiagM (k : GL (Fin n) L) → ρ k y - y ∈ jacU ρ) → ∃ (y' : V) (ξ : GU σ n → ℂ), y' ∉ jacU ρ ∧ (∀ t : GU σ n, IsDiagM (t : GL (Fin n) L) → ρ t y' - ξ t • y' ∈ jacU ρ) ∧ ∀ k ∈ KU σ n, IsDiagM (k : GL (Fin n) L) → ξ k = 1 := by
  first | exact @GlobalTheory.CompanionTheory.EigTorus.eigU_complete | exact GlobalTheory.CompanionTheory.EigTorus.eigU_complete | (intros; apply GlobalTheory.CompanionTheory.EigTorus.eigU_complete <;> assumption)
end _root_.GlobalTheory.T
