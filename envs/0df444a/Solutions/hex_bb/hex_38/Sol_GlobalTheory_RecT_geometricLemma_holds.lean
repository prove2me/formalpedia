-- Prove2me | solution 1 for GlobalTheory.RecT.geometricLemma_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:18:43.134085+00:00
-- url     : https://prove2.me/submissions/29fb62ca-3ddc-4f94-9b51-8141ea369fca

import Mathlib
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BernsteinZelevinskyFinitenessHolds
import Definitions.hex_cc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaFiltrationHolds
import Definitions.hex_34.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaOfFiltration
import Definitions.hex_9c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodToralOfIsSubquotientProdIrr
import Theorems.hex_69.hex_d1.Thm_GlobalTheory_bernsteinZelevinskyFiniteness_holds
import Theorems.hex_92.hex_d7.Thm_GlobalTheory_geometricLemmaFiltration_holds
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_geometricLemma_of_filtration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.RecT
open GlobalTheory GlobalTheory.RecT
theorem solution : GlobalTheory.Published.GeometricLemma := by
  exact GlobalTheory.geometricLemma_of_filtration GlobalTheory.bernsteinZelevinskyFiniteness_holds GlobalTheory.geometricLemmaFiltration_holds
