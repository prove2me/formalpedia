-- Prove2me | solution 2 for GlobalTheory.T.jetOperator_bideterminantBasis_repr_isAlgebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:51:03.494903+00:00
-- url     : https://prove2.me/submissions/f4d86f30-fce0-4cb9-8643-7eea3c5f8052

import Mathlib
import Definitions.hex_ed.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraicStatement
import Theorems.hex_b2.hex_1e.Thm_GlobalTheory_JetAlg_repr_jetOp_isAlgebraic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] {a b : ℕ} (lam : ι → Formalism.BasicNotions.DomWeight a) (lam' : ι → Formalism.BasicNotions.DomWeight b) (J : (DVar ι a b →₀ ℕ) → ℂ) (nn : ι → ℕ), (∀ m, IsAlgebraic ℚ (J m)) → JetInVV ℂ lam lam' nn → ∀ (i : Formalism.L2.DIV.VVIdx lam') (j : Formalism.L2.DIV.VVIdx lam), IsAlgebraic ℚ ((Formalism.L2.DIV.bVV ℂ lam').repr (jetOp lam lam' J nn (Formalism.L2.DIV.bVV ℂ lam j)) i) := by
  first | exact @GlobalTheory.JetAlg.repr_jetOp_isAlgebraic | exact GlobalTheory.JetAlg.repr_jetOp_isAlgebraic | (intros; apply GlobalTheory.JetAlg.repr_jetOp_isAlgebraic <;> assumption)
end _root_.GlobalTheory.T
