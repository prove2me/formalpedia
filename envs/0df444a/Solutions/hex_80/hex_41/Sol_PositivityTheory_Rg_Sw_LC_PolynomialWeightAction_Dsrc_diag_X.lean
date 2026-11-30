-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.PolynomialWeightAction.Dsrc_diag_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T11:45:24.395811+00:00
-- url     : https://prove2.me/submissions/991f526f-9f32-4d37-844e-374d7f879ec1

import Definitions.hex_2c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PairSym
import Definitions.hex_f3.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_TransvectionInv
import Theorems.hex_24.hex_23.Thm_PositivityTheory_Rg_Sw_LC_PolynomialWeightAction_Dsrc_inl
import Theorems.hex_d5.hex_35.Thm_PositivityTheory_Rg_Sw_LC_PolynomialWeightAction_Dsrc_inr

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.PolynomialWeightAction
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.LC.PolynomialWeightAction
theorem _root_.solution (l : Fin n) (v : FinalTheorems m n) :
    Dsrc (m := m) l l (X v) = C ((wgt l (Finsupp.single v 1) : ℤ) : ℂ) * X v := by
  rcases v with ⟨k, a⟩ | ⟨k, b⟩
  · rw [Dsrc_inl]
    by_cases hk : k = l
    · subst hk; simp [wgt, Finsupp.single_apply]
    · simp [wgt, Finsupp.single_apply, hk, Ne.symm hk]
  · rw [Dsrc_inr]
    by_cases hk : k = l
    · subst hk; simp [wgt, Finsupp.single_apply]
    · simp [wgt, Finsupp.single_apply, hk, Ne.symm hk]
end PositivityTheory.Rg.Sw.LC.PolynomialWeightAction
