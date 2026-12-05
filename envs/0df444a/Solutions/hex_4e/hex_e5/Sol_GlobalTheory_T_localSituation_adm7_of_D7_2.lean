-- Prove2me | solution 2 for GlobalTheory.T.localSituation_adm7_of_D7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:54:11.306304+00:00
-- url     : https://prove2.me/submissions/1c06ff97-8ddb-44ee-a2d9-74b549a92b8c

import Mathlib
import Definitions.hex_94.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FontaineBoundsAllRecords
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_94.hex_49.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FontaineBoundsAllRecordsStatement
import Theorems.hex_b4.hex_09.Thm_GlobalTheory_Per_FontaineAll_fontaine_bounds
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
theorem _root_.solution : ∀ D : D7, LocalSituation.adm7 D := by
  first
  | exact (fun D => (GlobalTheory.Per.FontaineAll.fontaine_bounds D))
  | (intros; exact (fun D => (GlobalTheory.Per.FontaineAll.fontaine_bounds D)))
  | (apply GlobalTheory.Per.FontaineAll.fontaine_bounds <;> first | assumption | infer_instance)
