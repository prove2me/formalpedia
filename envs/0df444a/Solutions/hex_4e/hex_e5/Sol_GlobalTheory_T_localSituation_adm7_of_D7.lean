-- Prove2me | solution 1 for GlobalTheory.T.localSituation_adm7_of_D7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:30:53.929718+00:00
-- url     : https://prove2.me/submissions/10f29dec-1977-4ae0-ad7c-aa6449fc7ce2

import Mathlib
import Definitions.hex_94.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FontaineBoundsAllRecords
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_94.hex_49.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FontaineBoundsAllRecordsStatement
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Fontaine_adm7_all
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, LocalSituation.adm7 D := by
  first | exact @GlobalTheory.CompanionTheory.Fontaine.adm7_all | exact GlobalTheory.CompanionTheory.Fontaine.adm7_all | (intros; apply GlobalTheory.CompanionTheory.Fontaine.adm7_all <;> assumption)
