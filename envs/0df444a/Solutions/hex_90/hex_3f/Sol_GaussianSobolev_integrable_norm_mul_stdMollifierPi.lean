-- Prove2me | solution 1 for GaussianSobolev.integrable_norm_mul_stdMollifierPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:03.751166+00:00
-- url     : https://prove2.me/submissions/c40bb1b8-bc38-4f48-a9db-527e1b819a28

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_97.hex_39.Thm_GaussianSobolev_stdMollifierPi_contDiff
import Theorems.hex_45.hex_df.Thm_GaussianSobolev_stdMollifierPi_hasCompactSupport


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z : E n => ‖z‖ * stdMollifierPi n ε z) volume := by
  -- ‖z‖ * ρ_ε(z) is continuous
  have h_cont : Continuous (fun z : E n => ‖z‖ * stdMollifierPi n ε z) :=
    continuous_norm.mul (stdMollifierPi_contDiff hε).continuous
  -- The support is contained in the support of ρ_ε which is compact
  have h_supp : HasCompactSupport (fun z : E n => ‖z‖ * stdMollifierPi n ε z) :=
    (stdMollifierPi_hasCompactSupport hε).mul_left
  exact h_cont.integrable_of_hasCompactSupport h_supp
end GaussianSobolev
