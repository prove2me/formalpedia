-- Prove2me | solution 1 for GlobalTheory.T.exists_witt_complement_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:45.571501+00:00
-- url     : https://prove2.me/submissions/9e609a16-195d-4f27-ba2d-a795dff93d47

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWittComplementFrame
import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_91.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWittComplementFrameStatement
import Theorems.hex_78.hex_e2.Thm_GlobalTheory_CompanionTheory_CFin_exists_witt_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∃ (m : ℕ) (Z : Matrix (Fin n) (Fin m) E) (Qi : Matrix (Idx r m) (Fin n) E), cT (σ : E →+* E) X * J * Z = 0 ∧ cT (σ : E →+* E) Y * J * Z = 0 ∧ Qi * frm X Z Y = 1 ∧ frm X Z Y * Qi = 1 := by
  first | exact @GlobalTheory.CompanionTheory.CFin.exists_witt_basis | exact GlobalTheory.CompanionTheory.CFin.exists_witt_basis | (intros; apply GlobalTheory.CompanionTheory.CFin.exists_witt_basis <;> assumption)
end _root_.GlobalTheory.T
