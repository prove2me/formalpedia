-- Prove2me | solution 1 for GlobalTheory.FockIsotypic.fis_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:12:51.939662+00:00
-- url     : https://prove2.me/submissions/f670d548-6d33-40f1-9ce8-4ef5c7cc28f7

import Mathlib
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_5d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FisSelfReNonneg
import Theorems.hex_bc.hex_4e.Thm_ReciprocityTheory_PGsh_fischer_add_left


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
theorem _root_.solution (P P' Q : MvPolynomial σ ℂ) : fis (P + P') Q = fis P Q + fis P' Q := by
  unfold fis
  rw [map_add, ReciprocityTheory.PGsh.fischer_add_left]
end GlobalTheory.FockIsotypic
