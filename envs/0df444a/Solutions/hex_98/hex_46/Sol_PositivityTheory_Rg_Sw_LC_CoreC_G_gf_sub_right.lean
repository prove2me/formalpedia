-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.CoreC.G.gf_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T11:54:25.763814+00:00
-- url     : https://prove2.me/submissions/1996b93b-b863-466c-9061-36edaf216541

import Definitions.hex_0f.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_CoreSt
import Definitions.hex_b8.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_BfSmulRight
import Theorems.hex_74.hex_9b.Thm_PositivityTheory_Rg_Sw_LC_CoreC_G_gf_add_right
import Theorems.hex_99.hex_c3.Thm_PositivityTheory_Rg_Sw_LC_CoreC_G_gf_neg_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finsupp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.CoreC PositivityTheory.Rg.Sw.LC.CoreC.G
variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable (w : (τ →₀ ℕ) → ℂ)
namespace PositivityTheory.Rg.Sw.LC.CoreC.G
theorem _root_.solution (p q q' : MvPolynomial τ ℂ) : gf w p (q - q') = gf w p q - gf w p q' := by
  rw [sub_eq_add_neg, gf_add_right, gf_neg_right, ← sub_eq_add_neg]
end PositivityTheory.Rg.Sw.LC.CoreC.G
