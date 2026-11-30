-- Prove2me | solution 1 for GlobalTheory.Shin.sum_psiG_mul_star_cusp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:58:35.039056+00:00
-- url     : https://prove2.me/submissions/dd49a9fa-d9c7-4745-957b-c72fb4f15837

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Theorems.hex_ef.hex_09.Thm_GlobalTheory_Shin_PrimOrth_sum_hc_cusp
import Theorems.hex_49.hex_98.Thm_GlobalTheory_T_primitiveFunctionCharpolyGL_harishChandra_recursion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
namespace GlobalTheory.Shin
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F], ∀ (θ : AlgebraicClosure F →* ℂ)
    (S : F[X] → ℂ) (n k : ℕ), S 1 = 0 →
    ∑ᶠ x, psiG S n x * star (cusp θ n k x) = ∑ᶠ x, chG S n x * star (cusp θ n k x) := by
  intro F _ _ θ S n k hS
  haveI := Fintype.ofFinite (GL (Fin n) F)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hz : ∀ a ∈ Finset.range n, ∑ x : GL (Fin n) F,
      hc a (n - a) (psiG S a) (fun _ => 1) n x * star (cusp θ n k x) = 0 := by
    intro a ha
    have := GlobalTheory.Shin.PrimOrth.sum_hc_cusp θ S hS n k a (Finset.mem_range.1 ha)
    rwa [finsum_eq_sum_of_fintype] at this
  simp_rw [GlobalTheory.T.primitiveFunctionCharpolyGL_harishChandra_recursion F S n, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ), Finset.sum_eq_zero hz, sub_zero]
end GlobalTheory.Shin
