-- Prove2me | solution 1 for GlobalTheory.T.minimal_parabolic_scales_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:41:22.217487+00:00
-- url     : https://prove2.me/submissions/65e069e0-10d0-495e-bdaa-4d9c842441a0

import Mathlib
import Definitions.hex_28.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicScalesIsotropic
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_22.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicScalesIsotropicStatement
import Theorems.hex_4c.hex_a0.Thm_GlobalTheory_CompanionTheory_RedCov_exists_sends_of_rat_mem_minPar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsWittFrame σ J X Y → ∀ δ ∈ ratPts σ J, δ ∈ minPar σ J X → ∃ e : E, e ≠ 0 ∧ Sends σ J δ (e • Xᵀ 0) (Xᵀ 0) := by
  first | exact @GlobalTheory.CompanionTheory.RedCov.exists_sends_of_rat_mem_minPar | exact GlobalTheory.CompanionTheory.RedCov.exists_sends_of_rat_mem_minPar | (intros; apply GlobalTheory.CompanionTheory.RedCov.exists_sends_of_rat_mem_minPar <;> assumption)
end _root_.GlobalTheory.T
