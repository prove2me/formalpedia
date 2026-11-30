-- Prove2me | solution 1 for Formalism.L2.Pj.conj_mem_AAbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:03:04.793761+00:00
-- url     : https://prove2.me/submissions/93099094-602d-4a93-b300-0fb5c81a3263

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_14.hex_18.Thm_Formalism_L2_Pj_algebraMap_conj_smul
import Theorems.hex_98.hex_e6.Thm_Formalism_L2_Pj_bB_ne
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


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
attribute [local instance] Formalism.L2.Pj.instStarHermitianHost
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) {a : D.host.E} (ha : a ∈ D.host.AA) : D.host.conj a ∈ D.host.AAbar := by
  obtain ⟨hB, hB'⟩ := bB_ne D
  unfold Host.AA Host.AA0 at ha
  unfold Host.AAbar
  rw [← div_eq_mul_inv] at ha ⊢
  rw [mem_div_iff_of_ne_zero hB] at ha
  rw [mem_div_iff_of_ne_zero hB']
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (mem_coeIdeal _).1 hy
  have hz0 : D.host.conj⁻¹ • z ∈ D.host.𝔟 := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 hz
  obtain ⟨w, hw, hw'⟩ := (mem_coeIdeal _).1 (ha _ ((mem_coeIdeal _).2 ⟨_, hz0, rfl⟩))
  refine (mem_coeIdeal _).2 ⟨D.host.conj • w, Ideal.smul_mem_pointwise_smul _ _ _ hw, ?_⟩
  rw [algebraMap_conj_smul, hw', map_mul, ← algebraMap_conj_smul, smul_inv_smul]
end Formalism.L2.Pj
