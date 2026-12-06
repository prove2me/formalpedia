-- Prove2me | solution 2 for GlobalTheory.T.levelCover_larger_coeffField_lying_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:54:10.863306+00:00
-- url     : https://prove2.me/submissions/59f5db07-50fd-4cda-bbc5-76e9ca5b657f

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelCoverLargerCoeffFieldLyingOver
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_e2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelCoverLargerCoeffFieldLyingOverStatement
import Theorems.hex_57.hex_1e.Thm_GlobalTheory_FieldBC_frOver_isLev_ddBC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FieldBC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c c' : Coeff l) (hle : c.F ≤ c'.F) (n : ℕ) (d : DeltaDat Xo c n), (∀ (k : Type) [CommRing k] [Algebra c.F k] [Algebra c'.F k] [Algebra d.c₂.F k] [A₂ : Algebra (covCoeff hle d).F k] (h : AlgOver c c' hle k) (h₂ : AlgOver d.c₂ (covCoeff hle d) (le_covCoeff hle d) k) (y₂ : FrPt d.Xo₂ (covCoeff hle d) k) (y : FrPt Xo c' k), @FrOver E _ _ _ H Dw l Xo c' n (ddBC hle d) k _ _ A₂ y₂ y ↔ FrOver d (y₂.res (le_covCoeff hle d) h₂) (y.res hle h)) ∧ (d.IsLev → (ddBC hle d).IsLev) := by
  first | exact @GlobalTheory.FieldBC.frOver_isLev_ddBC | exact GlobalTheory.FieldBC.frOver_isLev_ddBC | (intros; apply GlobalTheory.FieldBC.frOver_isLev_ddBC <;> assumption)
end _root_.GlobalTheory.T
