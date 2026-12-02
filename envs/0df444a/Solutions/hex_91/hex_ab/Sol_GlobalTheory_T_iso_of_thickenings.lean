-- Prove2me | solution 1 for GlobalTheory.T.iso_of_thickenings
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:34:48.923262+00:00
-- url     : https://prove2.me/submissions/a70e207b-5ba9-45fd-879f-b69b563b8c0b

import Mathlib
import Definitions.hex_5c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickenings
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_58.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickeningsStatement
import Theorems.hex_f9.hex_a6.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_isoOfThick
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
set_option maxHeartbeats 1000000
theorem solution : IsoOfThick := by
  first
  | exact GlobalTheory.CompanionTheory.Formal.IsoThick.isoOfThick
  | (intros; exact GlobalTheory.CompanionTheory.Formal.IsoThick.isoOfThick)
  | (apply GlobalTheory.CompanionTheory.Formal.IsoThick.isoOfThick <;> first | assumption | infer_instance)
