-- Prove2me | solution 1 for Formalism.MainNotions.N.LocalShareBounds.counts_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:40:14.809993+00:00
-- url     : https://prove2.me/submissions/98491077-d4d0-44f2-bd53-5423e7c8be11

import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
import Definitions.hex_22.hex_d5.Def_Formalism_PeriodIntegrals_SqfRootsInj
import Definitions.hex_0c.hex_3c.Def_Formalism_PeriodIntegrals_SqfRootShift
import Definitions.hex_19.hex_57.Def_Formalism_PeriodIntegrals_SqfDivDeg
import Definitions.hex_fb.hex_90.Def_Formalism_PeriodIntegrals_SqfPrimeFactor
import Definitions.hex_18.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfRootsInj
import Definitions.hex_15.hex_ad.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfRootShift
import Definitions.hex_02.hex_12.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfDivDeg
import Definitions.hex_38.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimesDyadicRS
import Definitions.hex_3b.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarefreePrimeFactor_SqfPrimeFactorOf
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
import Theorems.hex_ef.hex_92.Thm_Formalism_MainNotions_N_LocalShareBounds_counts_of_sqf
import Theorems.hex_31.hex_8f.Thm_PI_SqfPrimeFactor_W_sqfPrimeFactor_of
import Theorems.hex_0b.hex_bc.Thm_primes_dyadic_range
import Theorems.hex_46.hex_59.Thm_squarefree_div_degree
import Theorems.hex_a8.hex_c6.Thm_squarefree_root_shift
import Theorems.hex_2e.hex_ce.Thm_squarefree_roots_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial
namespace Formalism.MainNotions.N.LocalShareBounds
theorem _root_.solution (D : D7) : Counts D :=
  counts_of_sqf squarefree_roots_injective squarefree_root_shift squarefree_div_degree
    (PI.SqfPrimeFactor.W.sqfPrimeFactor_of primes_dyadic_range) D
end Formalism.MainNotions.N.LocalShareBounds
