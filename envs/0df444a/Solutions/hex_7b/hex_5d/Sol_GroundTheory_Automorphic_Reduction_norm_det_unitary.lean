-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.norm_det_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:27.246832+00:00
-- url     : https://prove2.me/submissions/5fea1813-7acf-402a-b9a1-906824169370

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {n : ℕ} (k : unitaryGroup (Fin n) 𝕜) :
    ‖(k : Matrix (Fin n) (Fin n) 𝕜).det‖ = 1 := by
  have h : star (k : Matrix (Fin n) (Fin n) 𝕜) * k = 1 := k.2.1
  have h2 := congrArg Matrix.det h
  rw [det_mul, det_one, star_eq_conjTranspose, det_conjTranspose, RCLike.star_def, RCLike.conj_mul]
    at h2
  have h3 : ‖(k : Matrix (Fin n) (Fin n) 𝕜).det‖ ^ 2 = 1 := by exact_mod_cast h2
  nlinarith [norm_nonneg (k : Matrix (Fin n) (Fin n) 𝕜).det]
end GroundTheory.Automorphic.Reduction
