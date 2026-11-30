-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.dis_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:12:33.026927+00:00
-- url     : https://prove2.me/submissions/f4766fea-4a90-4e6f-b704-fb10a8d3d2c2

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
theorem _root_.solution {q : ℕ} (j k : ℕ) (hj : j < q) (hk : k < q) (h : Matrix (Fin 2) (Fin 2) ℤ)
    (H : h * !![1, (j : ℤ); 0, (q : ℤ)] = !![1, (k : ℤ); 0, (q : ℤ)]) : j = k := by
  have e00 := congrFun (congrFun H 0) 0
  have e01 := congrFun (congrFun H 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
  rw [e00] at e01
  have hj' : (j : ℤ) < q := by exact_mod_cast hj
  have hk' : (k : ℤ) < q := by exact_mod_cast hk
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have h0 : h 0 1 = 0 := by
    rcases lt_trichotomy (h 0 1) 0 with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  rw [h0] at e01
  exact_mod_cast (by linarith : (j : ℤ) = k)
end GlobalTheory.KZ.StabHecke
