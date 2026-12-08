-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RedCov.Simple.NormBound.continuous_euclidNorm_infComp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:41:53.058613+00:00
-- url     : https://prove2.me/submissions/6c448071-cc08-4167-9baa-c944ca60392a

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_5c.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicNormBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple GlobalTheory.CompanionTheory.RedCov.Simple.NormBound
open GroundTheory.Automorphic.Reduction
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
theorem solution (w : InfinitePlace F) :
    Continuous fun y : Fin N → AF F => euclidNorm (infComp w y) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold euclidNorm; try unfold infComp; first | fun_prop | continuity | measurability | simp_all | aesop)
