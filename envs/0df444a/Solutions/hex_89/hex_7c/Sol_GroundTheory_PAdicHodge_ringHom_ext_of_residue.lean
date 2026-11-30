-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ringHom_ext_of_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:15:35.137236+00:00
-- url     : https://prove2.me/submissions/a1e76925-df36-4d4c-814a-681ed38d79c5

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Theorems.hex_0e.hex_58.Thm_GroundTheory_PAdicHodge_frobeniusEquiv_symm_iterate_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (f g : WittVector p (ResidueField (normInteger K)) →+* normInteger K)
    (h : ∀ w, residue (normInteger K) (f w) = residue (normInteger K) (g w)) : f = g := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (normInteger K)
  have hT : ∀ a, f (teichmuller p a) = g (teichmuller p a) := by
    intro a
    have hn : ∀ n : ℕ, ‖((f (teichmuller p a) : normInteger K) : K) - g (teichmuller p a)‖ ≤
        ‖(ϖ : K)‖ ^ n := by
      intro n
      set b := (frobeniusEquiv (ResidueField (normInteger K)) p).symm^[n] a
      have ht : teichmuller p a = teichmuller p b ^ p ^ n := by
        rw [← map_pow, frobeniusEquiv_symm_iterate_pow]
      rw [ht, map_pow, map_pow]
      push_cast
      have h1 := norm_sub_le_unif_of_residue_eq hϖ (h (teichmuller p b))
      refine (norm_pow_prime_pow_sub_le p hϖ (norm_coe_integer_le_one _) (norm_coe_integer_le_one _)
        le_rfl (by simpa using h1) n).trans ?_
      exact pow_le_pow_of_le_one (norm_nonneg _) (norm_unif_lt_one hϖ).le (by omega)
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_unif_lt_one hϖ)
    have h0 := ge_of_tendsto' ht hn
    exact Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h0))
  have hmod : ∀ n : ℕ, (Ideal.Quotient.mk (span {(p : normInteger K) ^ n})).comp f =
      (Ideal.Quotient.mk (span {(p : normInteger K) ^ n})).comp g := by
    intro n
    apply WittVector.eq_of_apply_teichmuller_eq
    · refine ⟨n, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk (span {(p : normInteger K) ^ n})), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact mem_span_singleton_self _
    · intro x
      simp [hT x]
  ext w
  have := eq_of_forall_sub_mem_span_pow (K := K) (a := (p : normInteger K))
    (norm_natCast_prime_lt_one p) (x := f w) (y := g w) fun n => by
      have := congrArg (fun φ => φ w) (hmod n)
      simp only [RingHom.comp_apply] at this
      exact Ideal.Quotient.eq.1 this
  rw [this]
end GroundTheory.PAdicHodge
