-- Prove2me | solution 1 for Formalism.L2.Pj.conj_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:55:44.893223+00:00
-- url     : https://prove2.me/submissions/e5c8e2d4-1f25-4bd5-b9e3-eb900a6abc5a

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarUnitaryHost
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (x : D.host.E) : (D.host.conj⁻¹ : D.host.E ≃ₐ[ℚ] D.host.E) x = D.host.conj x := by
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, conj_conj]
end Formalism.L2.Pj
