-- Prove2me | solution 1 for GlobalTheory.SiegQ.cyclo_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:19:22.8165+00:00
-- url     : https://prove2.me/submissions/d0241e4a-0b84-419c-8781-b001c052b6ec

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
open GlobalTheory GlobalTheory.SiegQ
variable {R : Subring ℂ}
namespace GlobalTheory.SiegQ
theorem _root_.solution {c M : ℕ} (hc : 0 < c) (hM : 0 < M) (hcM : Nat.Coprime c M) {v : ℂ} (hv : v ^ M = 1)
    (h1 : v ^ c ≠ 1) (hR : v ∈ R) : (1 - v) ^ (c ^ 2) * (1 - v ^ c)⁻¹ ∈ R := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (v ^ c) ^ k = v := by
    obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcM hM.ne'
    refine ⟨k, ?_⟩
    have e : ∀ n : ℕ, v ^ n = v ^ (n % M) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n M, pow_add, pow_mul, hv, one_pow, one_mul]
    rw [← pow_mul, e, hk, ← e, pow_one]
  have h2 : 1 - v ^ c ≠ 0 := sub_ne_zero.mpr h1.symm
  have h3 : (1 - v) * (1 - v ^ c)⁻¹ = ∑ i ∈ Finset.range k, (v ^ c) ^ i := by
    have := mul_neg_geom_sum (v ^ c) k
    rw [hk] at this
    rw [← this]
    field_simp
  obtain ⟨j, hj⟩ : ∃ j, c ^ 2 = j + 1 := ⟨c ^ 2 - 1, by have := pow_pos hc 2; omega⟩
  rw [hj, pow_succ, mul_assoc, h3]
  exact R.mul_mem (R.pow_mem (R.sub_mem R.one_mem hR) _) (R.sum_mem fun i _ => R.pow_mem (R.pow_mem hR _) _)
end GlobalTheory.SiegQ
