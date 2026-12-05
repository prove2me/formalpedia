-- Prove2me | solution 1 for GlobalTheory.FourClauses.irreducibleAdmissibleGL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:10:22.325169+00:00
-- url     : https://prove2.me/submissions/da023d4b-a5ed-4f8f-8263-1863e1d2d593

import Mathlib
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_98.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideMore
import Definitions.hex_8d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleGL
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness
import Theorems.hex_3a.hex_8b.Thm_GlobalTheory_FourClauses_adm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem solution : GlobalTheory.Published.IrreducibleAdmissibleGL := by
  exact GlobalTheory.FourClauses.adm GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness
