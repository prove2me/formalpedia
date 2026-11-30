-- Prove2me | solution 1 for Formalism.MainNotions.KernelEntryData.fact_dinj_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:37:53.264622+00:00
-- url     : https://prove2.me/submissions/b7d01728-61a1-4a47-bea9-388f0ee66af0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.KernelEntryData
theorem _root_.solution : fact_dinj := by
  intro n' s s' s'' h
  unfold dLev at h
  have h1 := s.isLt
  have h2 := s'.isLt
  have h3 := s''.isLt
  apply Fin.ext
  by_cases a : s.val ≤ s'.val <;> by_cases b : s.val ≤ s''.val
  · have e1 : (s'.val + n' - s.val) % n' = s'.val - s.val := by
      rw [show s'.val + n' - s.val = (s'.val - s.val) + n' by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (s''.val + n' - s.val) % n' = s''.val - s.val := by
      rw [show s''.val + n' - s.val = (s''.val - s.val) + n' by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have e1 : (s'.val + n' - s.val) % n' = s'.val - s.val := by
      rw [show s'.val + n' - s.val = (s'.val - s.val) + n' by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (s''.val + n' - s.val) % n' = s''.val + n' - s.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have e2 : (s''.val + n' - s.val) % n' = s''.val - s.val := by
      rw [show s''.val + n' - s.val = (s''.val - s.val) + n' by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e1 : (s'.val + n' - s.val) % n' = s'.val + n' - s.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have e1 : (s'.val + n' - s.val) % n' = s'.val + n' - s.val := Nat.mod_eq_of_lt (by omega)
    have e2 : (s''.val + n' - s.val) % n' = s''.val + n' - s.val := Nat.mod_eq_of_lt (by omega)
    omega
end Formalism.MainNotions.KernelEntryData
