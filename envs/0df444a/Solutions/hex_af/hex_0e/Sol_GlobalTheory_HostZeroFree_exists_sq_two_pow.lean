-- Prove2me | solution 1 for GlobalTheory.HostZeroFree.exists_sq_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:47:57.399448+00:00
-- url     : https://prove2.me/submissions/8a5deb13-6c23-41aa-8e83-ac3a12adfe2d

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannZetaNeZeroOfMemIoo
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoprimeFourMulTwoPow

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
open GlobalTheory GlobalTheory.HostZeroFree
namespace GlobalTheory.HostZeroFree
theorem _root_.solution (a : ℤ) (ha : a % 8 = 1) (k : ℕ) :
    ∃ b : ℤ, Odd b ∧ (2 : ℤ) ^ (k + 3) ∣ b ^ 2 - a := by
  induction k with
  | zero => exact ⟨1, odd_one, by norm_num; omega⟩
  | succ k ih =>
    obtain ⟨b, hb, t, ht⟩ := ih
    rcases Int.even_or_odd t with ⟨s, hs⟩ | hodd
    · exact ⟨b, hb, s, by rw [ht, hs]; ring⟩
    · obtain ⟨u, hu⟩ := hodd.add_odd hb
      refine ⟨b + 2 ^ (k + 2), hb.add_even ⟨2 ^ (k + 1), by ring⟩, u + 2 ^ k, ?_⟩
      linear_combination ht + 2 ^ (k + 3) * hu
end GlobalTheory.HostZeroFree
