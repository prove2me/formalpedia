-- Prove2me | solution 2 for ThreeSum.TernaryPhysicalSources.histogram_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:03:25.447374+00:00
-- url     : https://prove2.me/submissions/f0543604-1c72-45fe-b59b-d3920b829597

import Definitions.hex_8c.hex_39.Def_Submission_ThreeSum_TernaryConvolution
import Definitions.hex_24.hex_32.Def_Submission_ThreeSum_TernaryPhysicalSources
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryPhysicalSources
open Finset
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryConvolution
variable {ι κ : Type*}
theorem solution {N : ℕ} (S : Finset ι) (word : ι → TritWord N) (A : TritWord N) :
    0 ≤ histogram S word A := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
