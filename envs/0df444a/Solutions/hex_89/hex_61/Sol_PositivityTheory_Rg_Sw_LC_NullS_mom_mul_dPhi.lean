-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.NullS.mom_mul_dPhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:39:06.922674+00:00
-- url     : https://prove2.me/submissions/58e8030e-ea44-47ad-8e8c-10bed4e0de70

import Definitions.hex_25.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PartialDerivQuadraticPairing
import Definitions.hex_5c.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_SumPderivXMem
import Theorems.hex_6b.hex_e8.Thm_PositivityTheory_Rg_Sw_LC_NullS_mom_dPhi
import Theorems.hex_15.hex_ae.Thm_PositivityTheory_Rg_Sw_LC_NullS_mom_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.NullS
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.LC.NullS
theorem _root_.solution (c : ℝ) (hc : 0 < c) (k : Fin m × Fin n × Bool) (U P : PX m n) :
    mom c (U * dPhi c k P) = -mom c (pderiv k U * P) := by
  have h := mom_dPhi c hc k (U * P)
  have e : U * dPhi c k P =
      (pderiv k (U * P) - C (c : ℂ) * X (k.1, k.2.1, !k.2.2) * (U * P)) - pderiv k U * P := by
    unfold dPhi
    rw [(pderiv k).leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [e, mom_sub c hc, h, zero_sub]
end PositivityTheory.Rg.Sw.LC.NullS
