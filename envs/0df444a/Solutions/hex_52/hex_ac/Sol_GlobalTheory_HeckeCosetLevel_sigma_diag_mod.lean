-- Prove2me | solution 1 for GlobalTheory.HeckeCosetLevel.sigma_diag_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:43.52714+00:00
-- url     : https://prove2.me/submissions/f4d8cac6-8d19-4117-89c6-4c011306d5f9

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ef.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeProductInvariant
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
open GlobalTheory GlobalTheory.HeckeCosetLevel
namespace GlobalTheory.HeckeCosetLevel
theorem _root_.solution (M q : ℕ) (σ : SL(2, ℤ))
    (hσ : (en σ 0 1 : ZMod M) = 0 ∧ (en σ 1 0 : ZMod M) = 0 ∧ (en σ 1 1 : ZMod M) = q) :
    let B := (σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1]
    (B 0 0 : ZMod M) = 1 ∧ (B 0 1 : ZMod M) = 0 ∧ (B 1 0 : ZMod M) = 0 ∧ (B 1 1 : ZMod M) = q := by
  intro B
  obtain ⟨s01, s10, s11⟩ := hσ
  have hd : (σ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := σ.2
  rw [Matrix.det_fin_two] at hd
  have hd' := congrArg (fun x : ℤ => (x : ZMod M)) hd
  simp only [en] at s01 s10 s11
  push_cast at hd'
  rw [s01, s10, s11] at hd'
  simp [B, Matrix.mul_apply, Fin.sum_univ_two, s01, s10, s11]
  linear_combination hd'
end GlobalTheory.HeckeCosetLevel
