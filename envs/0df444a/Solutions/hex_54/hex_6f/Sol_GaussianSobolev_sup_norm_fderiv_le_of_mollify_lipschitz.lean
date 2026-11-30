-- Prove2me | solution 1 for GaussianSobolev.sup_norm_fderiv_le_of_mollify_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:53.495271+00:00
-- url     : https://prove2.me/submissions/b725fe49-a718-44e8-bb4a-a15f94ed8c76

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_8e.hex_fa.Thm_GaussianSobolev_mollify_lipschitzWith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hf : LipschitzWith L f) (x : E n) :
    ‖fderiv ℝ (mollify ε f) x‖ ≤ L := by
  -- mollify ε f is L-Lipschitz
  have h_lip : LipschitzWith L (mollify ε f) := mollify_lipschitzWith hε hf
  -- Lipschitz constant bounds gradient
  exact norm_fderiv_le_of_lipschitz ℝ h_lip
end GaussianSobolev
