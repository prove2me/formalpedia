-- Prove2me | solution 1 for GlobalTheory.T.translateCoefficientDerivativeIntegralBounds_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:09.371764+00:00
-- url     : https://prove2.me/submissions/101797ef-16d4-42fb-8db3-293cad16959b

import Mathlib
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientDerivativeIntegralBoundsOfLa
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_a4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientDerivativeIntegralBoundsOfLaStatement
import Theorems.hex_25.hex_f6.Thm_GlobalTheory_SepReal_DerInt_derBounds_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : EmbLaws → PowInt → DecPow → LieBound → DerBounds := by
  first | exact @GlobalTheory.SepReal.DerInt.derBounds_of | exact GlobalTheory.SepReal.DerInt.derBounds_of | (intros; apply GlobalTheory.SepReal.DerInt.derBounds_of <;> assumption)
end _root_.GlobalTheory.T
