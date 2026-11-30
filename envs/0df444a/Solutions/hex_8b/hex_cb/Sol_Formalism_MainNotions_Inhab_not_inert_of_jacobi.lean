-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.not_inert_of_jacobi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:41:35.708949+00:00
-- url     : https://prove2.me/submissions/c0c22b7d-ea78-49b0-b233-39d2f423b5df

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) (p : ℕ) (h2 : p ≠ 2) (hq : p ≠ D.host.q) (hd : p ≠ D.host.d)
    (hj : jacobiSym (-(D.host.d : ℤ)) p = 1) : ¬ (G.IsResidueClassZero D p ∨ G.IsSg D p) := by
  by_cases hs : p ∈ D.host.small
  · have h : D.host.cls p = PrimeClass.ram2 := if_pos hs
    rintro (h' | h')
    · exact PrimeClass.noConfusion (h.symm.trans h')
    · exact PrimeClass.noConfusion (h.symm.trans h')
  have h : D.host.cls p = PrimeClass.splitK := by
    unfold Host.cls primeClass
    rw [if_neg hs, if_neg hq, if_neg hd, if_pos hj]
  rintro (h' | h')
  · have h'' : D.host.cls p = PrimeClass.inertClass := h'
    rw [h] at h''
    exact PrimeClass.noConfusion h''
  · have h'' : D.host.cls p = PrimeClass.signal := h'
    rw [h] at h''
    exact PrimeClass.noConfusion h''
end Formalism.MainNotions.Inhab
