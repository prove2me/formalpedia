-- Prove2me | solution 1 for GlobalTheory.FontaineAdmissible.fontaineProperties_all_places
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:43:57.671394+00:00
-- url     : https://prove2.me/submissions/1ed48592-8263-49f9-b708-66b91b126d42

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAtAll
import Definitions.hex_1a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontainePropertiesAllPlaces
import Theorems.hex_06.hex_a8.Thm_GlobalTheory_FontaineAll_fontaineAt_all
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.FontaineAdmissible
theorem solution : ∀ D : D7, Formalism.MainNotions.PairedCharacterCondition.FontaineAtPlacesOverL (D := D) := by
  intro D l _ K LL
  exact GlobalTheory.FontaineAll.fontaineAt_all D l K LL
