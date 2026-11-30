-- Prove2me | solution 1 for GlobalTheory.EisSep.re_im_summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:52:21.926369+00:00
-- url     : https://prove2.me/submissions/889e47e2-8513-43a9-b065-5fc46ede71f8

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEisensteinSlashNeOutsideGamma
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_EisSep_coe_pt
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF



set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.EisSep
open EisensteinSeries Complex
namespace GlobalTheory.EisSep
theorem _root_.solution (v : Fin 2 → ℤ) (n : ℕ) :
    ((v 0 : ℂ) * (pt n : ℂ) + v 1).re = v 1 ∧ ((v 0 : ℂ) * (pt n : ℂ) + v 1).im = v 0 * ((n : ℝ) + 1) := by
  rw [coe_pt]; constructor <;> simp
end GlobalTheory.EisSep
