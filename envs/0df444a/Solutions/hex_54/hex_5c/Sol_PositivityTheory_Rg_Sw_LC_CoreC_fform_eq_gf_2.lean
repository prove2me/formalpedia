-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.LC.CoreC.fform_eq_gf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:33.049796+00:00
-- url     : https://prove2.me/submissions/8639971a-bd85-4608-a543-36ffdaba6159

import Definitions.hex_b8.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_BfSmulRight
import Definitions.hex_38.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_CoeffSmulX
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open PositivityTheory.Rg.Sw.LC.CoreC
open PositivityTheory.Rg.Sw G
variable {m n : ℕ}
theorem solution (c : ℝ) (p q : PX m n) : fform c p q = gf (fun s => (wt c s : ℂ)) p q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
