-- Prove2me | solution 1 for GlobalTheory.T.adic_completion_regular_and_torsion_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:39.642283+00:00
-- url     : https://prove2.me/submissions/413d2e51-e686-4e22-a6c0-639b126a3c3c

import Mathlib
import Definitions.hex_8d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicCompletionRegularAndTorsionBounded
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_13.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicCompletionRegularAndTorsionBoundedStatement
import Theorems.hex_3d.hex_67.Thm_GlobalTheory_BSP_ComplLD_regular_and_torsion_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (L : Type) [CommRing L] (Q : Type) [CommRing Q] (i : L →+* Q) (d : L) (N : ℕ), d ∈ nonZeroDivisors L → (∀ (x : L) (m : ℕ), (l : L) ^ m * x ∈ Ideal.span {d} → (l : L) ^ N * x ∈ Ideal.span {d}) → IsCompl i (Ideal.span {(l : L)} ⊔ Ideal.span {d}) → i d ∈ nonZeroDivisors Q ∧ ∀ (x : Q) (m : ℕ), (l : Q) ^ m * x ∈ Ideal.span {i d} → (l : Q) ^ N * x ∈ Ideal.span {i d} := by
  first | exact @GlobalTheory.BSP.ComplLD.regular_and_torsion_bounded | exact GlobalTheory.BSP.ComplLD.regular_and_torsion_bounded | (intros; apply GlobalTheory.BSP.ComplLD.regular_and_torsion_bounded <;> assumption)
end _root_.GlobalTheory.T
