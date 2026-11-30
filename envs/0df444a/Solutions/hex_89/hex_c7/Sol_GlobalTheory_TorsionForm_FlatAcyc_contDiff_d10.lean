-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.contDiff_d10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:43.025772+00:00
-- url     : https://prove2.me/submissions/1132a895-da4d-4fcf-a974-fea39291f2aa

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Theorems.hex_ee.hex_d1.Thm_GlobalTheory_TorsionForm_FlatAcyc_dholo_eq_half_fderiv
import Theorems.hex_b0.hex_0a.Thm_GlobalTheory_TorsionForm_FlatAcyc_contDiff_half
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {g : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [Module ℂ W]
  [SMulCommClass ℝ ℂ W] [ContinuousConstSMul ℂ W]
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {F : (Fin g → ℂ) → W} (hF : ContDiff ℝ 2 F) (v : Fin g → ℂ) :
    ContDiff ℝ 1 (fun z => d10 F z v) := by
  simpa only [dholo_eq_half_fderiv] using contDiff_half hF (-Complex.I) v
end GlobalTheory.TorsionForm.FlatAcyc
