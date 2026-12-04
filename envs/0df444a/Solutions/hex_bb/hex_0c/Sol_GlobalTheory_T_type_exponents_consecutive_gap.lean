-- Prove2me | solution 1 for GlobalTheory.T.type_exponents_consecutive_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:07.941926+00:00
-- url     : https://prove2.me/submissions/c3041517-cb5e-4b33-8d9c-be7012b8e5ea

import Mathlib
import Definitions.hex_33.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TypeExponentsConsecutiveGap
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_4e.hex_ea.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TypeExponentsConsecutiveGapStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_c1.hex_7f.Thm_GlobalTheory_CompanionTheory_TypeGaps_gap_eq_nat_add_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)) (π : B.Mat k r → (Wq →L[ℂ] Wq)) (u : ℕ → ℝ), inWb k r z → 0 < Tz k r z → IsType k r z π u → (∀ i ∈ Finset.Ico 1 k, u (i + 1) + 1 ≤ u i) → ∀ i ∈ Finset.Icc 1 (k - 1), ∃ N : ℕ, u i - u (i + 1) = (N : ℝ) + 1 := by
  first | exact @GlobalTheory.CompanionTheory.TypeGaps.gap_eq_nat_add_one | exact GlobalTheory.CompanionTheory.TypeGaps.gap_eq_nat_add_one | (intros; apply GlobalTheory.CompanionTheory.TypeGaps.gap_eq_nat_add_one <;> assumption)
end _root_.GlobalTheory.T
