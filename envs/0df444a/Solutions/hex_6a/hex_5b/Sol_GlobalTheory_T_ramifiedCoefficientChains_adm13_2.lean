-- Prove2me | solution 2 for GlobalTheory.T.ramifiedCoefficientChains_adm13
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:48.473134+00:00
-- url     : https://prove2.me/submissions/90b78a6e-9944-4608-9c68-df4aa47f92e8

import Mathlib
import Definitions.hex_11.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGeneratorsAll
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_2a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGeneratorsAllStatement
import Theorems.hex_20.hex_e5.Thm_GlobalTheory_h1f_generators_of_record


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.RamifiedCoefficientChains.adm13 D := by
  first | exact @GlobalTheory.h1f_generators_of_record | exact GlobalTheory.h1f_generators_of_record | (intros; apply GlobalTheory.h1f_generators_of_record <;> assumption)
end _root_.GlobalTheory.T
