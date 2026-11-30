-- Prove2me | solution 1 for GlobalTheory.ThLift.gamma_le_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:49.527987+00:00
-- url     : https://prove2.me/submissions/b2829654-6e5a-42a1-abb3-4220b535e6f6

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
import Theorems.hex_a3.hex_dd.Thm_GlobalTheory_ThLift_cast_of_dvd
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
namespace GlobalTheory.ThLift
theorem _root_.solution {D M : ℕ} (h : D ∣ M) : CongruenceSubgroup.Gamma M ≤ CongruenceSubgroup.Gamma D := by
  intro γ h2
  rw [CongruenceSubgroup.Gamma_mem] at h2 ⊢
  exact ⟨by simpa using cast_of_dvd h _ 1 (by simpa using h2.1),
    by simpa using cast_of_dvd h _ 0 (by simpa using h2.2.1),
    by simpa using cast_of_dvd h _ 0 (by simpa using h2.2.2.1),
    by simpa using cast_of_dvd h _ 1 (by simpa using h2.2.2.2)⟩
end GlobalTheory.ThLift
