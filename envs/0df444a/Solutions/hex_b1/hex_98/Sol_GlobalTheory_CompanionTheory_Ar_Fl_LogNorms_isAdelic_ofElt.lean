-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.LogNorms.isAdelic_ofElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:28:43.728801+00:00
-- url     : https://prove2.me/submissions/e5cac0a1-1a62-4dde-b25b-02590b1c5b90

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelic
import Theorems.hex_22.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Fl_LogNorms_exists_int_mul_eq_integer
import Theorems.hex_55.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Fl_LogNorms_norm_le_one_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.LogNorms
namespace GlobalTheory.CompanionTheory.Ar.Fl.LogNorms
theorem _root_.solution (k : Type) [Field k] [NumberField k] (x : k) (hx : x ≠ 0) :
    (LogNorms.ofElt x).IsAdelic := by
  obtain ⟨n, hn, a, ha⟩ := exists_int_mul_eq_integer x
  obtain ⟨m, hm, b, hb⟩ := exists_int_mul_eq_integer x⁻¹
  have hfin : {p : Nat.Primes | (p : ℕ) ∣ (n * m).natAbs}.Finite := by
    refine Set.Finite.of_injOn (f := fun p : Nat.Primes => (p : ℕ))
      (t := ((n * m).natAbs.primeFactors : Set ℕ)) ?_ (fun _ _ _ _ h => Subtype.ext h)
      (Finset.finite_toSet _)
    intro p hp
    exact Finset.mem_coe.2 (Nat.mem_primeFactors.2
      ⟨p.2, hp, Int.natAbs_ne_zero.2 (mul_ne_zero hn hm)⟩)
  refine hfin.subset ?_
  rintro p ⟨ι, hι⟩
  by_contra hp
  have hnm : ¬ ((p : ℕ) : ℤ) ∣ n * m := fun h => hp (Int.natCast_dvd.1 h)
  have hpn : ¬ ((p : ℕ) : ℤ) ∣ n := fun h => hnm (h.mul_right m)
  have hpm : ¬ ((p : ℕ) : ℤ) ∣ m := fun h => hnm (h.mul_left n)
  have h1 : ‖ι x‖ ≤ 1 := norm_le_one_of_mul p ι ha hpn
  have h2 : ‖ι x⁻¹‖ ≤ 1 := norm_le_one_of_mul p ι hb hpm
  have h0 : 0 < ‖ι x‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hx)
  rw [map_inv₀, norm_inv] at h2
  have h3 : ‖ι x‖ = 1 := le_antisymm h1 ((inv_le_one₀ h0).1 h2)
  apply hι
  change Real.log ‖ι x‖ = 0
  rw [h3, Real.log_one]
end GlobalTheory.CompanionTheory.Ar.Fl.LogNorms
