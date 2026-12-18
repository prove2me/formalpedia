-- Prove2me | solution 1 for GlobalTheory.T.arith_form_difference_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T21:48:46.637713+00:00
-- url     : https://prove2.me/submissions/4836d1a2-99a0-48cf-b72b-7a2748636343

import Mathlib
import Definitions.hex_3e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBound
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_20.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBoundStatement
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_16.hex_60.Thm_GlobalTheory_TopPowDiff_abs_top_sub_le
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type 1) [AddCommGroup E] [Module ℝ E] (D : ℕ) (num : Form E D), IsSymm num → ∀ (G : Set E) (o x y h : E) (b : ℝ), x ∈ cone num G → y + h ∈ cone num G → h ∈ cone num G → (∀ N : Fin D → E, (∀ j, N j ∈ G) → |num (Fin.cons (x - y) N)| ≤ b * num (Fin.cons o N)) → (∀ (v : Fin D → E) (j : Fin D), num (Fin.cons o (Function.update v j (x - y))) = 0) → |num (fun _ => x) - num (fun _ => y)| ≤ b * ∑ i : Fin (D + 1), num (Fin.cons o fun j : Fin D => if (j : ℕ) < i then y else y + (2 : ℝ) • h) := by
  first | exact @GlobalTheory.TopPowDiff.abs_top_sub_le | exact GlobalTheory.TopPowDiff.abs_top_sub_le | (intros; apply GlobalTheory.TopPowDiff.abs_top_sub_le <;> assumption)
end _root_.GlobalTheory.T
