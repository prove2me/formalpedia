-- Prove2me | solution 1 for GlobalTheory.QuadPrim.isPrimitive_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:41:36.641658+00:00
-- url     : https://prove2.me/submissions/4be77db7-d951-40e1-86f6-99ab301d6c4e

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.QuadPrim
namespace GlobalTheory.QuadPrim
theorem _root_.solution {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (α : DirichletCharacter ℂ m) (β : DirichletCharacter ℂ n)
    (hα : α.IsPrimitive) (hβ : β.IsPrimitive) :
    DirichletCharacter.IsPrimitive
      (DirichletCharacter.changeLevel (dvd_mul_right m n) α *
        DirichletCharacter.changeLevel (dvd_mul_left n m) β) := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  set A := DirichletCharacter.changeLevel (dvd_mul_right m n) α with hA
  set B := DirichletCharacter.changeLevel (dvd_mul_left n m) β with hB
  have cA : A.conductor = m := by
    rw [hA, DirichletCharacter.conductor_changeLevel]; exact hα
  have cB : B.conductor = n := by
    rw [hB, DirichletCharacter.conductor_changeLevel]; exact hβ
  have h1 := DirichletCharacter.conductor_mul_dvd_lcm_conductor (A * B) B⁻¹
  have h2 := DirichletCharacter.conductor_mul_dvd_lcm_conductor (A * B) A⁻¹
  rw [mul_inv_cancel_right, DirichletCharacter.conductor_inv, cA, cB] at h1
  rw [mul_inv_cancel_comm, DirichletCharacter.conductor_inv, cA, cB] at h2
  have h3 : m ∣ DirichletCharacter.conductor (A * B) :=
    h.dvd_of_dvd_mul_right (h1.trans (Nat.lcm_dvd_mul _ _))
  have h4 : n ∣ DirichletCharacter.conductor (A * B) :=
    h.symm.dvd_of_dvd_mul_right (h2.trans (Nat.lcm_dvd_mul _ _))
  exact Nat.dvd_antisymm (DirichletCharacter.conductor_dvd_level _)
    (h.mul_dvd_of_dvd_of_dvd h3 h4)
end GlobalTheory.QuadPrim
