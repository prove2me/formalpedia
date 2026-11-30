-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.two_mul_localLength_le_maxLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:53:14.518145+00:00
-- url     : https://prove2.me/submissions/aa13dc1d-ba43-481b-8581-464c4c11c715

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Theorems.hex_3f.hex_5f.Thm_Formalism_MainNotions_G_Joints_localLength_le_ceil_log_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) (hx : Real.exp 1 ≤ L.sc.x) (p : ℕ)
    (hp : p.Prime) (hc : IsResidueClassZero D p) : 2 * L1 D L.sc p ≤ L2 D L.sc := by

  unfold Formalism.MainNotions.G.L2
  gcongr
  apply le_csSup
  · refine ⟨⌈256 * Real.log L.sc.x⌉₊, ?_⟩
    rintro l ⟨q, hq, -, rfl⟩
    exact localLength_le_ceil_log_mul L hS hx q hq
  · exact ⟨p, hp, hc, rfl⟩
end Formalism.MainNotions.G.Joints
