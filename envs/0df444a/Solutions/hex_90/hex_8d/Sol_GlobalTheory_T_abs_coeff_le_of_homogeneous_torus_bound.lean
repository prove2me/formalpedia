-- Prove2me | solution 1 for GlobalTheory.T.abs_coeff_le_of_homogeneous_torus_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:06:32.96917+00:00
-- url     : https://prove2.me/submissions/657e0fc5-15fc-4a58-a9b0-70c6ebb7a8ed

import Mathlib
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsCoeffLeOfHomogeneousTorusBound
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_88.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsCoeffLeOfHomogeneousTorusBoundStatement
import Theorems.hex_2d.hex_8a.Thm_GlobalTheory_HSAmp_CoefTorus_coeff_le_of_torus_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D q : ℕ) (T : MvPolynomial (Fin (D + 1)) ℤ) (M : ℝ), T.IsHomogeneous q → (∀ z : Fin (D + 1) → ℂ, z 0 = 1 → (∀ l, ‖z l‖ = 1) → ‖aeval z T‖ ≤ M) → ∀ α, |((coeff α T : ℤ) : ℝ)| ≤ M := by
  first | exact @GlobalTheory.HSAmp.CoefTorus.coeff_le_of_torus_bound | exact GlobalTheory.HSAmp.CoefTorus.coeff_le_of_torus_bound | (intros; apply GlobalTheory.HSAmp.CoefTorus.coeff_le_of_torus_bound <;> assumption)
end _root_.GlobalTheory.T
