-- Prove2me | solution 1 for GlobalTheory.elementDenominator_adm7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:31:24.073757+00:00
-- url     : https://prove2.me/submissions/b401b94e-1b10-4555-8b9e-912aee81e2a0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_c1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGeneratedLatticeStatement
import Definitions.hex_d2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ElementDenominatorAdm7
import Theorems.hex_6c.hex_a4.Thm_GlobalTheory_T_h1f_generated_lattice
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
theorem solution : ∀ D : D7, Formalism.MainNotions.ElementDenominator.adm7 D := by
  intro D l _ _ K LL _ T _
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  exact @GlobalTheory.T.h1f_generated_lattice l _ (D.loc l) (D.locA l) (D.locT l) K LL (Fintype.ofFinite _) T _
