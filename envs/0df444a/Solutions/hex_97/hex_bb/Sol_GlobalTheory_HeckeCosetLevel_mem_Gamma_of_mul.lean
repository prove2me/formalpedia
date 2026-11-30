-- Prove2me | solution 1 for GlobalTheory.HeckeCosetLevel.mem_Gamma_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:42:03.961089+00:00
-- url     : https://prove2.me/submissions/81f2fe23-433c-43f9-bdd3-3b97065a0189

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
theorem _root_.solution (M q : ℕ) (hqM : Nat.Coprime q M) (N : SL(2, ℤ)) (B m : Matrix (Fin 2) (Fin 2) ℤ)
    (hm : (N : Matrix (Fin 2) (Fin 2) ℤ) * B = m)
    (b00 : (B 0 0 : ZMod M) = 1) (b01 : (B 0 1 : ZMod M) = 0) (b10 : (B 1 0 : ZMod M) = 0) (b11 : (B 1 1 : ZMod M) = q)
    (h00 : (m 0 0 : ZMod M) = 1) (h01 : (m 0 1 : ZMod M) = 0) (h10 : (m 1 0 : ZMod M) = 0) (h11 : (m 1 1 : ZMod M) = q) :
    N ∈ CongruenceSubgroup.Gamma M := by
  have hu : IsUnit (q : ZMod M) := by
    have := (ZMod.unitOfCoprime q hqM).isUnit
    rwa [ZMod.coe_unitOfCoprime] at this
  have e : ∀ i j, ((m i j : ℤ) : ZMod M) = ((N : Matrix (Fin 2) (Fin 2) ℤ) i 0 : ZMod M) * (B 0 j : ZMod M) +
      ((N : Matrix (Fin 2) (Fin 2) ℤ) i 1 : ZMod M) * (B 1 j : ZMod M) := by
    intro i j; rw [← hm]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  rw [b00, b10, h00] at e00
  rw [b01, b11, h01] at e01
  rw [b00, b10, h10] at e10
  rw [b01, b11, h11] at e11
  simp only [mul_one, mul_zero, add_zero, zero_add] at e00 e01 e10 e11
  refine CongruenceSubgroup.Gamma_mem.mpr ⟨e00.symm, ?_, e10.symm, ?_⟩
  · exact (hu.mul_left_eq_zero).mp e01.symm
  · exact hu.mul_right_cancel (by rw [one_mul]; exact e11.symm)
end GlobalTheory.HeckeCosetLevel
