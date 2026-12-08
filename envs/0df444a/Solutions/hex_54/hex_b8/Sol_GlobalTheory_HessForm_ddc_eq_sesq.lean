-- Prove2me | solution 1 for GlobalTheory.HessForm.ddc_eq_sesq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T03:59:13.430029+00:00
-- url     : https://prove2.me/submissions/7a2922ef-1356-446f-8299-e3a5228ad855

import Mathlib
import Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
import Definitions.hex_bf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivApplyEq
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_HessForm_re_sesq_self
import Theorems.hex_5c.hex_d8.Thm_GlobalTheory_HessForm_fderiv_apply_eq
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_32.hex_76.Thm_GlobalTheory_PoincareLower_ddc_eq
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula GlobalTheory.HodgeDomain
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HessForm
variable {ι : Type} [Fintype ι] {p q : ℕ}
namespace GlobalTheory.HessForm
theorem _root_.solution {f : Pt ι p q → ℝ} {z : Pt ι p q} (hf : ContDiffAt ℝ 2 (fun v => f (unflat v)) (flat z))
    (ξ : Pt ι p q) : ddc f z ξ = (sesq (hess (fun v => f (unflat v)) (flat z)) ξ ξ).re := by
  rw [GlobalTheory.PoincareLower.ddc_eq hf, re_sesq_self, fderiv_apply_eq hf, fderiv_apply_eq hf]
end GlobalTheory.HessForm
