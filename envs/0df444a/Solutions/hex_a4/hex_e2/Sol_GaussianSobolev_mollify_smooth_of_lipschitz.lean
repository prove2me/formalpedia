-- Prove2me | solution 1 for GaussianSobolev.mollify_smooth_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:22.307896+00:00
-- url     : https://prove2.me/submissions/1c28e805-f272-40b4-8192-285972d8f0e3

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_98.hex_c0.Thm_GaussianSobolev_mollify_eq_convolution
import Theorems.hex_97.hex_39.Thm_GaussianSobolev_stdMollifierPi_contDiff
import Theorems.hex_45.hex_df.Thm_GaussianSobolev_stdMollifierPi_hasCompactSupport


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε f) := by
  have h_int : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  rw [mollify_eq_convolution f]
  apply HasCompactSupport.contDiff_convolution_right mulLR
  · exact stdMollifierPi_hasCompactSupport hε
  · exact h_int
  · exact stdMollifierPi_contDiff hε
end GaussianSobolev
