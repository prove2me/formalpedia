-- Prove2me | solution 1 for GlobalTheory.T.length_formula_of_total_mass_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:53:20.547525+00:00
-- url     : https://prove2.me/submissions/1b63f6c6-a939-4eac-8e7c-222f3f9587d8

import Mathlib
import Definitions.hex_93.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFormulaOfTotalMassOne
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_cc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFormulaOfTotalMassOneStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_5a.hex_98.Thm_GlobalTheory_CompanionTheory_Mass_Rank_mass_formula_of_total_mass_one
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Base1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Densx.MassOne → Prop1 := by
  first | exact @GlobalTheory.CompanionTheory.Mass.Rank.mass_formula_of_total_mass_one | exact GlobalTheory.CompanionTheory.Mass.Rank.mass_formula_of_total_mass_one | (intros; apply GlobalTheory.CompanionTheory.Mass.Rank.mass_formula_of_total_mass_one <;> assumption)
end _root_.GlobalTheory.T
