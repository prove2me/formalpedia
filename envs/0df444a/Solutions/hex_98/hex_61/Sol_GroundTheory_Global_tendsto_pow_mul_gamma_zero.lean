-- Prove2me | solution 1 for GroundTheory.Global.tendsto_pow_mul_gamma_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:00:34.671029+00:00
-- url     : https://prove2.me/submissions/f0099673-8d31-4baf-af8a-bde3af4bee41

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Theorems.hex_e9.hex_65.Thm_P2M_GroundTheory_Global_Gamma__residue_zero_908bfa1194d3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField InfinitePlace NumberField.Units Complex Topology Filter Set
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution :
    Tendsto (fun s : ℂ ↦ s ^ (nrRealPlaces K + nrComplexPlaces K) *
      (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K)) (𝓝[≠] 0)
      (𝓝 (2 ^ (nrRealPlaces K + nrComplexPlaces K))) := by
  have h := (Gammaℝ_residue_zero.pow (nrRealPlaces K)).mul
    (Gammaℂ_residue_zero.pow (nrComplexPlaces K))
  rw [← pow_add] at h
  refine h.congr fun s ↦ ?_
  ring
end GroundTheory.Global
