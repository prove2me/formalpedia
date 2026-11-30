-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.apply_self_ne_zero_of_isUpperTriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:51:15.379359+00:00
-- url     : https://prove2.me/submissions/47aeb6b0-d69b-421b-907c-f69401d3afbc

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
variable {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {b : GL (Fin n) 𝕜}
    (hb : (b : Matrix (Fin n) (Fin n) 𝕜).IsUpperTriangular) (i : Fin n) :
    (b : Matrix (Fin n) (Fin n) 𝕜) i i ≠ 0 := by
  have hdet : (b : Matrix (Fin n) (Fin n) 𝕜).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
  rw [det_of_isUpperTriangular hb] at hdet
  exact Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ i)
end GroundTheory.Automorphic.Reduction
