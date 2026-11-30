-- Prove2me | solution 1 for GlobalTheory.QuadPrim.eq_of_eqOn_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:30:56.202091+00:00
-- url     : https://prove2.me/submissions/dcdf4a54-a24b-4885-a21c-54e4af84eaa2

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Theorems.hex_c5.hex_ba.Thm_GlobalTheory_QuadPrim_changeLevel_nat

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
theorem _root_.solution {N L M : ℕ} [NeZero N] [NeZero L] (hM : M ≠ 0)
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ L)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (h : ∀ a : ℕ, a.Coprime M → χ (a : ZMod N) = ψ (a : ZMod L)) :
    N = L ∧ ∀ a : ℕ, χ (a : ZMod N) = ψ (a : ZMod L) := by
  have : NeZero (N * L * M) := ⟨mul_ne_zero (mul_ne_zero (NeZero.ne N) (NeZero.ne L)) hM⟩
  have hN : N ∣ N * L * M := (dvd_mul_right N L).mul_right M
  have hL : L ∣ N * L * M := (dvd_mul_left L N).mul_right M
  have key : DirichletCharacter.changeLevel hN χ = DirichletCharacter.changeLevel hL ψ := by
    apply MulChar.ext
    intro u
    have hu := ZMod.val_coe_unit_coprime u
    rw [← ZMod.natCast_zmod_val (u : ZMod (N * L * M)), changeLevel_nat χ hN hu,
      changeLevel_nat ψ hL hu]
    exact h _ (hu.coprime_dvd_right (dvd_mul_left M _))
  have hNL : N = L := by
    have := congrArg DirichletCharacter.conductor key
    rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at this
    exact hχ.symm.trans (this.trans hψ)
  subst hNL
  refine ⟨rfl, fun a => ?_⟩
  rw [DirichletCharacter.changeLevel_injective hN key]
end GlobalTheory.QuadPrim
