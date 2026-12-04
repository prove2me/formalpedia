-- Prove2me | solution 1 for GlobalTheory.T.vector_length_formula_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:53:57.260486+00:00
-- url     : https://prove2.me/submissions/9a9d92aa-9716-4ae0-bf02-f50713c4084d

import Mathlib
import Definitions.hex_3e.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorLengthFormulaOfParts
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_71.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorLengthFormulaOfPartsStatement
import Theorems.hex_c1.hex_ef.Thm_GlobalTheory_CompanionTheory_Mass_One_vector_length_formula_up_to_constant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Mass
set_option maxHeartbeats 1000000
theorem solution : CoCpt → LocMass → Prop1 := by
  first | exact @GlobalTheory.CompanionTheory.Mass.One.vector_length_formula_up_to_constant | (intros; apply GlobalTheory.CompanionTheory.Mass.One.vector_length_formula_up_to_constant <;> all_goals assumption)
