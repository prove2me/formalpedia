-- Prove2me | solution 1 for GlobalTheory.IntTate.exists_poly_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:20.811161+00:00
-- url     : https://prove2.me/submissions/bf9d0e61-54a7-435a-8b08-96b622cd0e41

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
import Theorems.hex_cd.hex_33.Thm_GlobalTheory_IntTate_exists_poly_small
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_SES_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.IntTate
theorem _root_.solution (n m : ℕ) (z : PadicAlgCl l) (hz : IsPrimitiveRoot z (l ^ (n + m + 1))) (k : ℕ) :
    ∃ P : W[X], aeval z P = z ^ k ∧
      ∀ j, P.coeff j ≠ 0 → j < (l ^ (n + m + 1)).totient ∧ (l ^ m ∣ j ↔ l ^ m ∣ k) := by
  have hp := hl.out
  have hM : 0 < l ^ m := pow_pos hp.pos m
  have hw : IsPrimitiveRoot (z ^ (l ^ m)) (l ^ (n + 1)) :=
    hz.pow (pow_pos hp.pos _) (by ring)
  have htot : (l ^ (n + m + 1)).totient = (l ^ (n + 1)).totient * l ^ m := by
    rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp]; ring
  obtain ⟨R, hR1, hR2⟩ := exists_poly_small (K := W) (pow_pos hp.pos _) hw (k / l ^ m)
  refine ⟨expand W (l ^ m) R * X ^ (k % l ^ m), ?_, fun j hj => ?_⟩
  · rw [map_mul, expand_aeval, hR2, aeval_X_pow, ← pow_mul, ← pow_add, Nat.div_add_mod]
  · rw [coeff_mul_X_pow'] at hj
    split_ifs at hj with h
    swap
    · exact absurd rfl hj
    rw [coeff_expand hM] at hj
    split_ifs at hj with hd
    swap
    · exact absurd rfl hj
    obtain ⟨t, ht⟩ := hd
    rw [ht, Nat.mul_div_cancel_left _ hM] at hj
    have h1 : t + 1 ≤ (l ^ (n + 1)).totient := lt_of_le_of_lt (le_natDegree_of_ne_zero hj) hR1
    have h2 := Nat.mul_le_mul_right (l ^ m) h1
    have h3 := Nat.mod_lt k hM
    have h4 : j = l ^ m * t + k % l ^ m := by omega
    refine ⟨?_, ?_⟩
    · rw [htot, h4]; nlinarith
    · rw [h4, Nat.dvd_add_right (Dvd.intro _ rfl), Nat.dvd_mod_iff dvd_rfl]
end GlobalTheory.IntTate
