-- Prove2me | solution 1 for GlobalTheory.T.partial_flag_smooth_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:49:39.958459+00:00
-- url     : https://prove2.me/submissions/5fd58900-d74a-4d8d-a70d-20b0216a4afd

import Mathlib
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmeticStatement
import Theorems.hex_a9.hex_c4.Thm_GlobalTheory_FlagZ_smooth_dim_isArithVar_part


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1)), SmoothOfRelativeDimension (Nat.card (CellVar a l)) (str a l) ∧ topologicalKrullDim (Part a l) = (Nat.card (CellVar a l) + 1 : ℕ) ∧ GlobalTheory.IsArithVar (str a l) (Nat.card (CellVar a l)) := by
  first | exact @GlobalTheory.FlagZ.smooth_dim_isArithVar_part | exact GlobalTheory.FlagZ.smooth_dim_isArithVar_part | (intros; apply GlobalTheory.FlagZ.smooth_dim_isArithVar_part <;> assumption)
end _root_.GlobalTheory.T
