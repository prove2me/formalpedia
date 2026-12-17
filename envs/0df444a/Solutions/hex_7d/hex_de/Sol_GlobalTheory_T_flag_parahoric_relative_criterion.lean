-- Prove2me | solution 1 for GlobalTheory.T.flag_parahoric_relative_criterion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:09.261067+00:00
-- url     : https://prove2.me/submissions/358b75ec-835d-49f8-bbd0-4902bd1a668e

import Mathlib
import Definitions.hex_0a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagParahoricRelativeCriterion
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_dd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagParahoricRelativeCriterionStatement
import Theorems.hex_5c.hex_12.Thm_GlobalTheory_FlagBundle_FrameChange_par_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} {m k : ι → ℕ} {K : Type} [Field K] (O : Subring K) (A B A' : GlobalTheory.FlagBundle.Mat m K), GlobalTheory.FlagBundle.Par 0 O A → GlobalTheory.FlagBundle.Par k ⊤ (A * B⁻¹) → (GlobalTheory.FlagBundle.Par 0 O A' ∧ GlobalTheory.FlagBundle.Par k ⊤ (A' * B⁻¹) ↔ GlobalTheory.FlagBundle.Par k O (A' * A⁻¹)) := by
  first | exact @GlobalTheory.FlagBundle.FrameChange.par_iff | exact GlobalTheory.FlagBundle.FrameChange.par_iff | (intros; apply GlobalTheory.FlagBundle.FrameChange.par_iff <;> assumption)
end _root_.GlobalTheory.T
