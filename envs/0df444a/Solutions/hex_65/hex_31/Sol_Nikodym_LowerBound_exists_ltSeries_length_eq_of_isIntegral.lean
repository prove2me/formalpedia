-- Prove2me | solution 1 for Nikodym.LowerBound.exists_ltSeries_length_eq_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:11:30.202266+00:00
-- url     : https://prove2.me/submissions/f9f1c680-735d-4ae1-95ec-7cbb09bc7d57

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
namespace Nikodym.LowerBound
theorem _root_.solution [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ L : LTSeries (PrimeSpectrum S), L.length = l.length ∧
      PrimeSpectrum.comap (algebraMap R S) L.last = l.last := by
  induction l using RelSeries.inductionOn' with
  | singleton x =>
    obtain ⟨Q, hQ, hQx⟩ := (Ideal.nonempty_primesOver (S := S) x.asIdeal).some
    refine ⟨RelSeries.singleton _ ⟨Q, hQ⟩, by simp, ?_⟩
    ext1
    simpa [PrimeSpectrum.comap_asIdeal] using hQx.over.symm
  | snoc l x hx ih =>
    obtain ⟨L, hlen, hlast⟩ := ih
    have hlt : l.last.asIdeal < x.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hx
    have hle : L.last.asIdeal.comap (algebraMap R S) ≤ x.asIdeal := by
      rw [← PrimeSpectrum.comap_asIdeal, hlast]
      exact hlt.le
    obtain ⟨Q, hLQ, hQ, hQx⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime x.asIdeal L.last.asIdeal hle
    have hLQ' : L.last < ⟨Q, hQ⟩ := by
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
      refine lt_of_le_of_ne hLQ fun h ↦ hlt.ne ?_
      have h' := congrArg (Ideal.comap (algebraMap R S)) h
      rwa [← PrimeSpectrum.comap_asIdeal, hlast, hQx] at h'
    refine ⟨L.snoc ⟨Q, hQ⟩ hLQ', by simp [hlen], ?_⟩
    ext1
    simpa [PrimeSpectrum.comap_asIdeal] using hQx
end Nikodym.LowerBound
