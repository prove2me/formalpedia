-- Prove2me | solution 1 for GlobalTheory.CuspRep.Central.infId_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:31.247145+00:00
-- url     : https://prove2.me/submissions/6ef9184b-d226-4da4-b361-518f863c2911

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Theorems.hex_eb.hex_4c.Thm_GlobalTheory_CuspRep_Central_lie_scalar
import Theorems.hex_34.hex_c8.Thm_GlobalTheory_CuspRep_Central_rs_exp
import Theorems.hex_62.hex_9c.Thm_GlobalTheory_CuspRep_RankOne_lie_scalar
import Theorems.hex_c9.hex_d6.Thm_GlobalTheory_CuspRep_expU_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.Central
theorem _root_.solution (π : CuspSub E a) (y : (Cinf E)ˣ) : infId E y ∈ scal π := by
  rw [← expU_log y]
  obtain ⟨c, hc⟩ := lie_scalar π fun i => Complex.log (y.val i)
  exact ⟨_, fun ψ hψ => rs_exp _ c ψ (hc ψ hψ)⟩
end GlobalTheory.CuspRep.Central
