-- Prove2me | solution 1 for GlobalTheory.FlatHessian.riem_flatOf_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:24:44.132945+00:00
-- url     : https://prove2.me/submissions/df886607-f6b8-41d7-bbfe-35890aefa061

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_da.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureFormVerticalRiemannStatement
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogVerticalStatement
import Definitions.hex_d4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialMixedDerivativeStatement
import Definitions.hex_87.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatChernLogHessian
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
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatHessian
namespace GlobalTheory.FlatHessian
theorem _root_.solution {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (a c : Fin g) :
    riem (flatOf T (ev a)) (flatOf T (Complex.I • ev c)) = (T.map Complex.im)⁻¹ c a := by
  simp [riem, flatOf, ev, Pi.single_apply, vecMul, dotProduct, apply_ite Complex.re,
    apply_ite Complex.im]
end GlobalTheory.FlatHessian
