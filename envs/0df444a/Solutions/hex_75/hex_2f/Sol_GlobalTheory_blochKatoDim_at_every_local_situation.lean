-- Prove2me | solution 1 for GlobalTheory.blochKatoDim_at_every_local_situation
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:20:28.944239+00:00
-- url     : https://prove2.me/submissions/51eb47f3-a795-4844-903a-781c5f411805

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimensionFormulaConcretePeriodRingsStatement
import Definitions.hex_93.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimFormulaAllLocalSituations
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_T_blochKatoDimensionFormula_concretePeriodRings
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
open GlobalTheory
theorem solution : ∀ D : D7, Formalism.MainNotions.RamifiedCoefficientChains.adm12 D := by
  intro D l _ K LL _
  exact GlobalTheory.T.blochKatoDimensionFormula_concretePeriodRings l (D.loc l) (D.locA l) (D.locT l) K LL
