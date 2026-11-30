-- Prove2me | solution 1 for GlobalTheory.T.exists_adapted_basis_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:45:15.266134+00:00
-- url     : https://prove2.me/submissions/529bcb9c-8afb-4a26-8412-50000dd1ec91

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedBasisOrthogonal
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedBasisOrthogonalStatement
import Theorems.hex_0a.hex_e2.Thm_GlobalTheory_FockCompare_exists_adapted_of_isOrthDec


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
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (s : InvFam V) (P N : Submodule D.host.E V.V) (τ₀ : D.what₂.Tau), IsOrthDec V τ₀ P N → (∀ τ, (∀ x ∈ P, s τ x = x) ∧ ∀ x ∈ N, s τ x = -x) → ∃ b : Module.Basis (Fin V.rank) D.host.E V.V, Adapted V b s := by
  first | exact @GlobalTheory.FockCompare.exists_adapted_of_isOrthDec | exact GlobalTheory.FockCompare.exists_adapted_of_isOrthDec | (intros; apply GlobalTheory.FockCompare.exists_adapted_of_isOrthDec <;> assumption)
end _root_.GlobalTheory.T
