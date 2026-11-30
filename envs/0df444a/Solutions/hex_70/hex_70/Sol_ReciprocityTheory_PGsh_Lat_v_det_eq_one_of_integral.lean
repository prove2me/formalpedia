-- Prove2me | solution 1 for ReciprocityTheory.PGsh.Lat.v_det_eq_one_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T15:50:21.288374+00:00
-- url     : https://prove2.me/submissions/c85bb38a-802f-42a3-983d-e308bfe56333

import Mathlib
import Definitions.hex_9f.hex_46.Def_ReciprocityTheory_DualLattices_NearIdentityColengthStatement
import Definitions.hex_0c.hex_fe.Def_ReciprocityTheory_DualLattices_VDetEqOneOfIntegral
import Theorems.hex_ee.hex_dd.Thm_ReciprocityTheory_PGsh_IsIntegralMat_det_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.PGsh
open Matrix
open ReciprocityTheory.PGsh.Lat
variable {K : Type} [Field K] {v : Valuation K NNReal} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace ReciprocityTheory.PGsh.Lat
theorem _root_.solution {U V : Matrix ι ι K} (hU : IsIntegralMat v U)
    (hV : IsIntegralMat v V) (hUV : U * V = 1) : v U.det = 1 := by
  refine le_antisymm hU.det_le_one ?_
  calc (1 : NNReal) = v U.det * v V.det := by
        rw [← map_mul, ← Matrix.det_mul, hUV, Matrix.det_one, map_one]
    _ ≤ v U.det * 1 := mul_le_mul_of_nonneg_left hV.det_le_one (zero_le)
    _ = v U.det := mul_one _
end ReciprocityTheory.PGsh.Lat
