-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.subR_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:01:29.688868+00:00
-- url     : https://prove2.me/submissions/83b85414-0391-460c-9fe2-8fcdcd36ed4b

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_3f.hex_c0.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_C
import Theorems.hex_40.hex_06.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_X_false
import Theorems.hex_72.hex_72.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_X_true

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (v w : Matrix (Fin m) (Fin m) ℂ) : (subR (n := n) v).comp (subR w) = subR (w * v) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨a, i, _ | _⟩
  · simp only [AlgHom.comp_apply, subR_X_false, map_sum, map_mul, subR_C]
    simp only [Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul, ← mul_assoc, ← C_mul]
    exact Finset.sum_comm
  · simp only [AlgHom.comp_apply, subR_X_true, map_sum, map_mul, subR_C]
    simp only [Finset.mul_sum, Matrix.mul_apply, star_sum, star_mul', map_sum, Finset.sum_mul, ← mul_assoc, ← C_mul]
    exact Finset.sum_comm
end PositivityTheory.Rg.Sw.FFTSteps.CA
