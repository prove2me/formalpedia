-- Prove2me | solution 1 for GlobalTheory.T.flag_hom_keeps_radical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:27.808718+00:00
-- url     : https://prove2.me/submissions/02b19b75-95dc-41ef-899a-66ff09c277e8

import Mathlib
import Definitions.hex_4e.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagHomKeepsRadical
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagHomKeepsRadicalStatement
import Theorems.hex_62.hex_55.Thm_GlobalTheory_FlagQ_keepsRad_toPt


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
theorem _root_.solution : ∀ (Y : GlobalTheory.ProjVar.Var ℚ) (φ : (GlobalTheory.ProjVar.proj ℚ 0).Fn →ₐ[ℚ] Y.Fn), (GlobalTheory.FlagBundle.ratOf (GlobalTheory.ProjVar.proj ℚ 0)).IsHom (GlobalTheory.FlagBundle.ratOf Y) φ (GlobalTheory.FlagQ.toPt Y) → GlobalTheory.FlagBundle.KeepsRad (GlobalTheory.FlagBundle.ratOf (GlobalTheory.ProjVar.proj ℚ 0)) (GlobalTheory.FlagBundle.ratOf Y) φ (GlobalTheory.FlagQ.toPt Y) := by
  first | exact @GlobalTheory.FlagQ.keepsRad_toPt | exact GlobalTheory.FlagQ.keepsRad_toPt | (intros; apply GlobalTheory.FlagQ.keepsRad_toPt <;> assumption)
end _root_.GlobalTheory.T
