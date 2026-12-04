-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Arith.Lev.dgamOk_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:14:06.66925+00:00
-- url     : https://prove2.me/submissions/34558b35-5671-4f53-818f-254e72c507c4

import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_38.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_ArithP
import Theorems.hex_9b.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_Arith_DGamM_pos
import Theorems.hex_2f.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_Arith_prime_le_of_dvd_DGamM
import Theorems.hex_8e.hex_4f.Thm_Formalism_L2_GlobalTheoryTheory_Arith_log_DGamM_le
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Arith
variable {N : NumDatum} {Lv : Lev N}
namespace Formalism.L2.GlobalTheoryTheory.Arith
namespace Lev
theorem _root_.solution (h : Lv.DGam ∣ DGamM N) : Lev.DGamOk N Lv := by
  have hpos : 0 < Lv.DGam := Nat.pos_of_dvd_of_pos h (DGamM_pos N)
  refine ⟨hpos, fun p hp hd => prime_le_of_dvd_DGamM N hp (hd.trans h), le_trans ?_ (log_DGamM_le N)⟩
  exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.le_of_dvd (DGamM_pos N) h)
end Lev
end Formalism.L2.GlobalTheoryTheory.Arith
