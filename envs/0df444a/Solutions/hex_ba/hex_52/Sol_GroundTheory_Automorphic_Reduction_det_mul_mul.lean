-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.det_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:07:54.520145+00:00
-- url     : https://prove2.me/submissions/779c090f-f525-4994-af2d-8a25341672f2

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open MeasureTheory
open scoped Pointwise ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution (b a k : AdelicGLn.AdelicGL K n) :
    (ideleModule K (AdelicGLn.det K n (b * a * k)) : ℝ) =
      (ideleModule K (AdelicGLn.det K n b) : ℝ) * (ideleModule K (AdelicGLn.det K n a) : ℝ) *
        (ideleModule K (AdelicGLn.det K n k) : ℝ) := by
  rw [map_mul, map_mul, map_mul, map_mul, Positive.val_mul, Positive.val_mul]
end GroundTheory.Automorphic.Reduction
