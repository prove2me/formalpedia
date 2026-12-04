-- Prove2me | solution 1 for GlobalTheory.IntTerm.liesAt_ptOfMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:49.448884+00:00
-- url     : https://prove2.me/submissions/d53a2399-5cb8-4349-a11b-8eb060967711

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J s Y : Matrix (Fin n) (Fin n) E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {u v A Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
namespace GlobalTheory.IntTerm
theorem _root_.solution (h : ∃ w, LiesAt w Z) : LiesAt (ptOfMat Z) Z := by
  rw [ptOfMat, dif_pos h]; exact h.choose_spec
end GlobalTheory.IntTerm
