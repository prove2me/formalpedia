-- Prove2me | solution 1 for GlobalTheory.T.flag_point_in_some_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:29.843778+00:00
-- url     : https://prove2.me/submissions/e5dbc183-b510-409a-b1f6-c3aae958f766

import Mathlib
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCellStatement
import Theorems.hex_71.hex_f7.Thm_GlobalTheory_FlagZ_exists_mem_range_cell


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
theorem _root_.solution : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1)) (x : Part a l), ∃ w : ι → Equiv.Perm (Fin N), x ∈ Set.range (cell a l w) := by
  first | exact @GlobalTheory.FlagZ.exists_mem_range_cell | exact GlobalTheory.FlagZ.exists_mem_range_cell | (intros; apply GlobalTheory.FlagZ.exists_mem_range_cell <;> assumption)
end _root_.GlobalTheory.T
