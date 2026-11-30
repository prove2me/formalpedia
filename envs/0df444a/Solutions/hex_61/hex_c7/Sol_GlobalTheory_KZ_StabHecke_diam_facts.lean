-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.diam_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:14:12.019263+00:00
-- url     : https://prove2.me/submissions/e0e7afdc-990f-4f15-b239-c7d6b653d97d

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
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
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.StabHecke
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.StabHecke
theorem _root_.solution {N l d : ℕ} {σ : SL(2, ℤ)} (h : IsDiam N l d σ) :
    (N : ℤ) ∣ σ 1 0 ∧ (l : ℤ) ∣ σ 1 0 ∧ (N : ℤ) ∣ σ 1 1 - d ∧ σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hN, hl⟩ := Subgroup.mem_inf.mp h1
  rw [CongruenceSubgroup.Gamma0_mem] at hN hl
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hN, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hl, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    simp only [en] at h2
    rw [h2]; simp
  · have := σ.2; rw [Matrix.det_fin_two] at this; exact this
end GlobalTheory.KZ.StabHecke
