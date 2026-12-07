-- Prove2me | solution 1 for GlobalTheory.FlagZ.isArithVar_hasHh_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:27:28.670153+00:00
-- url     : https://prove2.me/submissions/f60f03e6-0765-4abe-a6bd-f9779973ba4f

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmeticStatement
import Definitions.hex_93.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCountsStatement
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Theorems.hex_f3.hex_03.Thm_GlobalTheory_FlagZ_IsHh_eq_hh
import Theorems.hex_06.hex_6b.Thm_GlobalTheory_T_cell_variety_dimension_counts
import Theorems.hex_81.hex_78.Thm_GlobalTheory_T_partial_flag_smooth_arithmetic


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
open GlobalTheory GlobalTheory.FlagZ
namespace GlobalTheory.FlagZ
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ), GlobalTheory.IsArithVar (flStr ι N) (dimFl ι N) ∧
    (GlobalTheory.Published.ArExists → HasHh ι N) ∧
    ∀ (h : HasHh ι N) (Φ : Pol ι N →ₗ[ℝ] ℝ), IsHh ι N Φ → Φ = hh h := by
  intro ι _ N
  have hd := GlobalTheory.T.partial_flag_smooth_arithmetic ι (ι × Fin (N + 1)) N Prod.fst Prod.snd
  rw [(GlobalTheory.T.cell_variety_dimension_counts ι N).1] at hd
  exact ⟨hd.2.2, fun H => ((H ℤ _ _ _ hd.2.2).2 _ grLine).1, fun _ _ hΦ => hΦ.eq_hh hd.2.1⟩
end GlobalTheory.FlagZ
