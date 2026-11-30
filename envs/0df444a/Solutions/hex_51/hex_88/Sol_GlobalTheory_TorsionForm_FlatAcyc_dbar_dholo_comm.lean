-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.dbar_dholo_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:25:01.685957+00:00
-- url     : https://prove2.me/submissions/f1ff1208-314b-47a5-84b7-bccbdbe4cd65

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Theorems.hex_dc.hex_bf.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_eq_half_fderiv
import Theorems.hex_ee.hex_d1.Thm_GlobalTheory_TorsionForm_FlatAcyc_dholo_eq_half_fderiv
import Theorems.hex_ac.hex_35.Thm_GlobalTheory_TorsionForm_FlatAcyc_fderiv_half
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
theorem _root_.solution {F : (Fin g → ℂ) → W} (hF : ContDiff ℝ 2 F) (z v w : Fin g → ℂ) :
    d01 (fun z' => d10 F z' v) z w = d10 (fun z' => d01 F z' w) z v := by
  have hs := (hF.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  rw [dbar_eq_half_fderiv (fun z' => d10 F z' v), dholo_eq_half_fderiv (fun z' => d01 F z' w)]
  simp only [dholo_eq_half_fderiv F, dbar_eq_half_fderiv F]
  rw [fderiv_half hF, fderiv_half hF, fderiv_half hF, fderiv_half hF,
    hs.eq v w, hs.eq v (Complex.I • w), hs.eq (Complex.I • v) w, hs.eq (Complex.I • v) (Complex.I • w)]
  module
end GlobalTheory.TorsionForm.FlatAcyc
