-- Prove2me | solution 1 for GlobalTheory.Harm.colLie_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:10:42.810906+00:00
-- url     : https://prove2.me/submissions/a89b30b9-a7f6-4dae-91b7-5c94a6484eec

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Theorems.hex_0b.hex_e6.Thm_GlobalTheory_Harm_colDer_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (k l : κ) (P : Poly R T p q κ) :
    colLie R p q t k l P = ∑ a, X (xVar t a k) * pderiv (xVar t a l) P -
      ∑ b, X (yVar t b l) * pderiv (yVar t b k) P := colDer_apply t k l P
end GlobalTheory.Harm
