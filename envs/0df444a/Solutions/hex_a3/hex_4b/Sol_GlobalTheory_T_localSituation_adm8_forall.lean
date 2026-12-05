-- Prove2me | solution 1 for GlobalTheory.T.localSituation_adm8_forall
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:13:49.453642+00:00
-- url     : https://prove2.me/submissions/b36fd7a2-4408-43a3-89b6-55560fcbc417

import Mathlib
import Definitions.hex_8e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_Adm8AllRecords
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_c7.hex_20.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_Adm8AllRecordsStatement
import Theorems.hex_c7.hex_82.Thm_GlobalTheory_CompanionTheory_TateDualRow_blochKato_dimFormula_all_finiteExt_coeffField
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
theorem solution : ∀ D : D7, LocalSituation.adm8 D := by
  first | exact @GlobalTheory.CompanionTheory.TateDualRow.blochKato_dimFormula_all_finiteExt_coeffField | exact GlobalTheory.CompanionTheory.TateDualRow.blochKato_dimFormula_all_finiteExt_coeffField | (intros; apply GlobalTheory.CompanionTheory.TateDualRow.blochKato_dimFormula_all_finiteExt_coeffField <;> assumption)
