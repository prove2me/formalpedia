-- Prove2me | solution 1 for GlobalTheory.FockIsotypic.fis_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:32:29.411791+00:00
-- url     : https://prove2.me/submissions/e1681183-1a1d-4151-91b5-7c30ad7737fc

import Mathlib
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_5d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FisSelfReNonneg
import Theorems.hex_b9.hex_b5.Thm_ReciprocityTheory_PGsh_fischer_smul_left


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
open GlobalTheory GlobalTheory.FockIsotypic
variable {σ : Type} [Fintype σ]
namespace GlobalTheory.FockIsotypic
theorem _root_.solution (c : ℂ) (P Q : MvPolynomial σ ℂ) : fis (c • P) Q = c * fis P Q := by
  unfold fis
  rw [map_smul, ReciprocityTheory.PGsh.fischer_smul_left]
end GlobalTheory.FockIsotypic
