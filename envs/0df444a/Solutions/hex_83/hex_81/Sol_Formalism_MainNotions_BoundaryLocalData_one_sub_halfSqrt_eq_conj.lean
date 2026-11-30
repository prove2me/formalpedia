-- Prove2me | solution 1 for Formalism.MainNotions.BoundaryLocalData.one_sub_halfSqrt_eq_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:34:25.627311+00:00
-- url     : https://prove2.me/submissions/be92b547-5bb5-4817-8c3d-2c1491954f58

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Theorems.hex_f0.hex_da.Thm_Formalism_MainNotions_BoundaryLocalData_conj_sqrtMinusD
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BoundaryLocalData
open Formalism.BasicNotions NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
namespace Formalism.MainNotions.BoundaryLocalData
theorem _root_.solution (D : Formalism.BasicNotions.D7) :
    ((1 - w0 D : 𝓞 D.host.E) : D.host.E) = D.host.conj (w0 D : D.host.E) := by
  have hw : algebraMap (𝓞 D.host.E) D.host.E (w0 D) = (1 + D.host.sqrtMinusD) / 2 := rfl
  change algebraMap (𝓞 D.host.E) D.host.E (1 - w0 D) =
    D.host.conj (algebraMap (𝓞 D.host.E) D.host.E (w0 D))
  rw [map_sub, map_one, hw, map_div₀, map_add, map_one, conj_sqrtMinusD, map_ofNat]
  ring
end Formalism.MainNotions.BoundaryLocalData
