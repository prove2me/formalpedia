-- Prove2me | solution 1 for GlobalTheory.T.sign_involution_diagonal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:57:52.583688+00:00
-- url     : https://prove2.me/submissions/da7782d4-b201-46e7-aeb0-e6e107beff62

import Mathlib
import Definitions.hex_f1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignInvolutionDiagonalIff
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignInvolutionDiagonalIffStatement
import Theorems.hex_21.hex_29.Thm_GlobalTheory_SignBasis_signInv_diag_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (b : Module.Basis (Fin V.rank) D.host.E V.V), (∀ i j, i ≠ j → V.hT (b i) (b j) = 0) → ∀ (τ : D.what₂.Tau) (s : Module.End D.host.E V.V), (IsSignInv V τ s ∧ ∀ i, s (b i) = b i ∨ s (b i) = -b i) ↔ ∀ i, s (b i) = if 0 < (tauE D τ (V.hT (b i) (b i))).re then b i else -b i := by
  first | exact @GlobalTheory.SignBasis.signInv_diag_iff | exact GlobalTheory.SignBasis.signInv_diag_iff | (intros; apply GlobalTheory.SignBasis.signInv_diag_iff <;> assumption)
end _root_.GlobalTheory.T
