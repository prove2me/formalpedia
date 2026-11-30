-- Prove2me | solution 1 for LateralTheory.E.E4.integral_over_inverse_transcendental_of_local_at_infinity_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:52:35.766794+00:00
-- url     : https://prove2.me/submissions/e98cd6e5-3c65-4d66-a67f-2fe2c7a29ce7

import Mathlib
import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
import Theorems.hex_0a.hex_21.Thm_LateralTheory_E_E4_lgi_mult
import Theorems.hex_54.hex_b1.Thm_LateralTheory_E_E4_lgi_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution : LeafLocGlobInf := by
  intro k L _ _ _ t ht x h h0 hx hloc
  have ht0 : t ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  set s := t⁻¹
  have hs' : Transcendental k s := fun hh => ht (by simpa [s] using hh.inv)
  set R := Algebra.adjoin k {s}
  have hsR : s ∈ R := Algebra.subset_adjoin rfl
  have hs0 : s ≠ 0 := inv_ne_zero ht0

  have h1 : IsIntegral (Algebra.adjoin k {s, s⁻¹}) x := by
    refine lgi_mono ?_ x hx
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact Algebra.subset_adjoin (by simp [s])
  obtain ⟨M1, hM1⟩ := lgi_mult s s hsR hs0 x h1
  have hcR : aeval s h ∈ R := Polynomial.aeval_mem_adjoin_singleton k s
  have hh0 : h ≠ 0 := by rintro rfl; simp at h0
  have hc0 : aeval s h ≠ 0 := fun e => hs' ⟨h, hh0, e⟩
  obtain ⟨M2, hM2⟩ := lgi_mult s (aeval s h) hcR hc0 x hloc
  have hcop : IsCoprime ((X : k[X]) ^ M1) (h ^ M2) := by
    apply IsCoprime.pow
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff, coeff_zero_eq_eval_zero]
    exact h0
  obtain ⟨a, b, hab⟩ := hcop
  have hab' : aeval s a * s ^ M1 + aeval s b * (aeval s h) ^ M2 = 1 := by
    have := congrArg (aeval s) hab
    simpa using this
  have hxe : x = aeval s a * (s ^ M1 * x) + aeval s b * ((aeval s h) ^ M2 * x) := by
    linear_combination (-x) * hab'
  have hA : ∀ f : k[X], IsIntegral R (aeval s f) := fun f => by
    have : aeval s f ∈ R := Polynomial.aeval_mem_adjoin_singleton k s
    exact isIntegral_algebraMap (x := (⟨_, this⟩ : R))
  rw [hxe]
  exact ((hA a).mul hM1).add ((hA b).mul hM2)
end LateralTheory.E.E4
