-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.coeff_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:56:02.266103+00:00
-- url     : https://prove2.me/submissions/963b640f-2c3d-404d-af0d-a4e3c717668d

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
theorem _root_.solution (l e n : ℕ) (he : 0 < e) :
    coeff n (E K l e) = if n = e then 1 else if n = 0 then (l : K) else 0 := by
  unfold E
  rw [map_add, coeff_X_pow, ← map_natCast (C (R := K)) l, coeff_C]
  split_ifs <;> first | omega | simp
end GlobalTheory.BK.Cycle
