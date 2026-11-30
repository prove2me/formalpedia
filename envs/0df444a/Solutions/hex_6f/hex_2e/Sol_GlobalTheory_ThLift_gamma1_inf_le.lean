-- Prove2me | solution 1 for GlobalTheory.ThLift.gamma1_inf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:30.100106+00:00
-- url     : https://prove2.me/submissions/813474d3-c014-4b11-8e1e-e571d17f7229

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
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
theorem _root_.solution : ∀ (N L : ℕ), Nat.Coprime N L →
    CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma L ≤ CongruenceSubgroup.Gamma1 (N * L) := by
  intro N L hNL γ hγ
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hγ
  rw [CongruenceSubgroup.Gamma1_mem] at h1 ⊢
  rw [CongruenceSubgroup.Gamma_mem] at h2
  have key : ∀ a b : ℤ, (a : ZMod N) = b → (a : ZMod L) = b → (a : ZMod (N * L)) = b := by
    intro a b ha hb
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at ha hb ⊢
    push_cast
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 hNL) ha hb
  exact ⟨by simpa using key _ 1 (by simpa using h1.1) (by simpa using h2.1),
    by simpa using key _ 1 (by simpa using h1.2.1) (by simpa using h2.2.2.2),
    by simpa using key _ 0 (by simpa using h1.2.2) (by simpa using h2.2.2.1)⟩
end GlobalTheory.ThLift
