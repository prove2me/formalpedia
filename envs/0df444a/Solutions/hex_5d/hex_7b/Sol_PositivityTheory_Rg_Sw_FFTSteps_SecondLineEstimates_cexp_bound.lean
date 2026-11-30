-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.cexp_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:19:48.848215+00:00
-- url     : https://prove2.me/submissions/5b6ed674-56e1-4533-bd9a-8d3f64459194

import Definitions.hex_5e.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineB
import Definitions.hex_ba.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLine
import Theorems.hex_90.hex_a0.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_dl_pos
import Theorems.hex_3b.hex_4d.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_dl_mul
import Theorems.hex_a2.hex_a5.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_norm_cexp_le
import Theorems.hex_0a.hex_3c.Thm_P2M_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_sq_nonneg__1d5208d698db
import Theorems.hex_e1.hex_62.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_kb_nonneg
import Theorems.hex_9f.hex_cd.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_norm_trace_le
import Theorems.hex_e5.hex_47.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_trace_im


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps
open PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
variable {m n : ℕ}
variable (ε : Fin m → Bool) (c t : ℝ) (P : PX m n) (b : Matrix (Fin n) (Fin n) ℂ)
namespace PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
theorem _root_.solution (hb : b.IsHermitian) (hc : 0 < c) (z : ℂ) (hz : |z.im| ≤ dl c t b) (x : Fin m → Fin n → ℂ) :
    ‖Complex.exp (Complex.I * t * z * (b * gramX ε x).trace)‖ ≤ Real.exp (c / 4 * sq x) := by
  refine (norm_cexp_le t z _ (trace_im ε b hb x)).trans (Real.exp_le_exp.mpr ?_)
  have h1 := norm_trace_le ε b x
  have hs := sq_nonneg' x
  have hk := kb_nonneg b
  have hd := (dl_pos hc t b).le
  calc |t| * |z.im| * ‖(b * gramX ε x).trace‖ ≤ |t| * dl c t b * (kb b * sq x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) h1 (norm_nonneg _) (by positivity)
    _ = (|t| * dl c t b * kb b) * sq x := by ring
    _ ≤ c / 4 * sq x := mul_le_mul_of_nonneg_right (dl_mul hc t b) hs
end PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
