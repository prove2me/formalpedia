-- Prove2me | solution 1 for GlobalTheory.T.levi_matrix_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:19:18.9219+00:00
-- url     : https://prove2.me/submissions/b6d2b4f8-5325-4f8b-be84-f72d7bf653df

import Mathlib
import Definitions.hex_b5.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixOne
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_19.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixOneStatement
import Theorems.hex_84.hex_c8.Thm_GlobalTheory_CompanionTheory_KFin_LeviOne_leviMat_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}, IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → ∀ (A : Type) [CommRing A] [Algebra F A], leviMat σ J A X Y (1 : Matrix (Fin n) (Fin n) (A ⊗[F] E)) = 1 := by
  first | exact @GlobalTheory.CompanionTheory.KFin.LeviOne.leviMat_one | exact GlobalTheory.CompanionTheory.KFin.LeviOne.leviMat_one | (intros; apply GlobalTheory.CompanionTheory.KFin.LeviOne.leviMat_one <;> assumption)
end _root_.GlobalTheory.T
