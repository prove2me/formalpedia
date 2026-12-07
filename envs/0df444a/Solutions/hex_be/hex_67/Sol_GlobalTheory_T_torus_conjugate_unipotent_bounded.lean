-- Prove2me | solution 1 for GlobalTheory.T.torus_conjugate_unipotent_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:28.77049+00:00
-- url     : https://prove2.me/submissions/c4905b68-4825-4c0a-85d0-7a6a7981c737

import Mathlib
import Definitions.hex_23.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusConjugateUnipotentBounded
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_06.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusConjugateUnipotentBoundedStatement
import Theorems.hex_bd.hex_38.Thm_GlobalTheory_CompanionTheory_RapidDecay_torus_contracts_unipRad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ (Q : Set (GAd σ J)) (c : ℝ), IsCompact Q → 0 < c → ∀ s : Fin r, ∃ M : ℝ, 0 ≤ M ∧ ∀ m ∈ Q, m ∈ unipRad σ J (pre X s) → ∀ t ∈ cone r c, ∀ a, IsTorusElt σ J X Y t a → ∀ (w : InfinitePlace F) (τ : EmbOver E w) (i j : Fin n), ‖(archMat σ J τ (projArch σ J w (a⁻¹ * m * a)) - 1) i j‖ ≤ M / ratio t s := by
  first | exact @GlobalTheory.CompanionTheory.RapidDecay.torus_contracts_unipRad | exact GlobalTheory.CompanionTheory.RapidDecay.torus_contracts_unipRad | (intros; apply GlobalTheory.CompanionTheory.RapidDecay.torus_contracts_unipRad <;> assumption)
end _root_.GlobalTheory.T
