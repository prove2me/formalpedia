-- Prove2me | solution 1 for Erdos488.exists_dvd_window
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:20.809419+00:00
-- url     : https://prove2.me/submissions/797325ed-f51d-4ab8-9135-bd1e353e2053

import Mathlib
import Definitions.hex_37.hex_7a.Def_E488_Counting

section
open Finset Filter Topology

open scoped Classical

namespace Erdos488

lemma prime_lt_of_mem_S {u p : ℕ} (hu : u ∈ S) (hp : p.Prime) (hpu : p ∣ u) : p < 62 :=
  Nat.mem_smoothNumbers'.1 hu p hp hpu

lemma pos_of_mem_S {u : ℕ} (hu : u ∈ S) : 0 < u :=
  Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hu)

end Erdos488
end

open Finset
open scoped Classical
open Erdos488
theorem solution {u T : ℕ} (hu : u ∈ S) (hT : 1 ≤ T) (hTu : T < u) :
    ∃ d, d ∣ u ∧ T < d ∧ d ≤ 61 * T := by
  have hu0 := pos_of_mem_S hu
  have hne : ({d ∈ u.divisors | T < d}).Nonempty :=
    ⟨u, by simp [Nat.mem_divisors, hTu, hu0.ne']⟩
  have hdmem := min'_mem _ hne
  set d := ({d ∈ u.divisors | T < d}).min' hne with hd
  simp only [mem_filter, Nat.mem_divisors] at hdmem
  obtain ⟨⟨hdu, -⟩, hTd⟩ := hdmem
  refine ⟨d, hdu, hTd, ?_⟩
  have hd1 : d ≠ 1 := by omega
  have hp : d.minFac.Prime := Nat.minFac_prime hd1
  have hpd : d.minFac ∣ d := Nat.minFac_dvd d
  have hp62 : d.minFac < 62 := prime_lt_of_mem_S hu hp (hpd.trans hdu)
  have hq : d / d.minFac ≤ T := by
    by_contra hlt
    push Not at hlt
    have hmem : d / d.minFac ∈ ({d ∈ u.divisors | T < d}) := by
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨⟨(Nat.div_dvd_of_dvd hpd).trans hdu, hu0.ne'⟩, hlt⟩
    have h1 := min'_le _ _ hmem
    have h2 : d / d.minFac < d := Nat.div_lt_self (by omega) hp.one_lt
    rw [← hd] at h1
    omega
  calc d = d.minFac * (d / d.minFac) := (Nat.mul_div_cancel' hpd).symm
    _ ≤ 61 * T := Nat.mul_le_mul (by omega) hq
