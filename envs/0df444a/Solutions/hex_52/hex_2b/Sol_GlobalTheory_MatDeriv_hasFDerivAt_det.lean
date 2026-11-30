-- Prove2me | solution 1 for GlobalTheory.MatDeriv.hasFDerivAt_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:04:25.863331+00:00
-- url     : https://prove2.me/submissions/ad55b483-261e-4049-9d01-b1050d273108

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatDeriv
namespace GlobalTheory.MatDeriv
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (B : E → Matrix (Fin n) (Fin n) ℂ) (w : E)
    (hB : ∀ a b, DifferentiableAt ℝ (fun w' => B w' a b) w) :
    HasFDerivAt (fun w' => (B w').det)
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) •
        ∑ i, (∏ j ∈ Finset.univ.erase i, B w (σ j) j) • fderiv ℝ (fun w' => B w' (σ i) i) w) w := by
  have h2 := HasFDerivAt.sum (u := Finset.univ) (fun σ _ =>
      ((HasFDerivAt.finset_prod (u := Finset.univ) (g := fun i w' => B w' (σ i) i)
        (fun i _ => (hB (σ i) i).hasFDerivAt)).const_smul (Equiv.Perm.sign σ : ℂ)))
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' => ?_)
  simp only [det_apply', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Units.smul_def, Int.cast_smul_eq_zsmul]
  simp [zsmul_eq_mul]
end GlobalTheory.MatDeriv
