-- Prove2me | solution 1 for PrimeGaps.meets_of_DHL
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:53:11.459908+00:00
-- url     : https://prove2.me/submissions/107040e1-5746-43f5-918f-58360c8c07ea

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_5c.hex_1b.Thm_PrimeGaps_isolation

set_option autoImplicit false
section
/-! The analytic input is *a parameter*. It is the common-leading-coefficient
statement for admissible linear forms, not merely a bounded-gap assertion
for translates of a tuple. The conclusion uses actual consecutive primes. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {k : ℕ}







private theorem ZPrime.two_le {p : ℤ} (h : ZPrime p) : 2 ≤ p := by
  have := h.2.two_le
  omega

private theorem predecessor {p : ℤ} (hp : ZPrime p) (h : 2 < p) :
    ∃ a : ℤ, NextPrime a p := by
  classical
  let F := (Ico (2:ℤ) p).filter ZPrime
  have h2 : (2:ℤ) ∈ F := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,h⟩,by exact ⟨by decide,Nat.prime_two⟩⟩
  obtain ⟨a,ha,hmax⟩ := F.exists_max_image (fun z => z) ⟨_, h2⟩
  obtain ⟨hai,hap⟩ := mem_filter.mp ha
  refine ⟨a,hap,hp,(mem_Ico.mp hai).2,?_⟩
  intro z haz hzp hz
  exact not_le_of_gt haz (hmax z (mem_filter.mpr ⟨mem_Ico.mpr ⟨hz.two_le,hzp⟩,hz⟩))







private theorem first_two {B : Finset ℤ} (hh : ∃ u ∈ B, ∃ v ∈ B, u < v) :
    ∃ u ∈ B, ∃ v ∈ B, u < v ∧ ∀ z ∈ B, u ≤ z ∧ (u < z → v ≤ z) := by
  obtain ⟨a,ha,b,hb,hab⟩ := hh
  obtain ⟨u,hu,hu'⟩ := B.exists_min_image (fun z => z) ⟨a,ha⟩
  have hub : u < b := lt_of_le_of_lt (hu' a ha) hab
  obtain ⟨v,hv,hv'⟩ := (B.erase u).exists_min_image (fun z => z)
    ⟨b,mem_erase.mpr ⟨hub.ne',hb⟩⟩
  obtain ⟨hne,hvb⟩ := mem_erase.mp hv
  exact ⟨u,hu,v,hvb,lt_of_le_of_ne (hu' _ hvb) hne.symm,
    fun z hz => ⟨hu' z hz,fun hl => hv' z (mem_erase.mpr ⟨hl.ne',hz⟩)⟩⟩

/-- This is the passage from a sieve result to unbounded preceding gaps. -/
theorem meets_of_DHL (hL : DHL k) : Meets k PreGap := by
  intro s hs ha
  let D := s.sup Int.natAbs
  have hb (a : ℤ) (h : a ∈ s) : -(D:ℤ) ≤ a ∧ a ≤ (D:ℤ) := by
    have h' : a.natAbs ≤ D := le_sup (f:=Int.natAbs) h
    omega
  obtain ⟨B,hB,_,hpair,hbl⟩ := isolation hL hs ha hb
  obtain ⟨u,hu,v,hv,huv,hfirst⟩ := first_two hpair
  have hbu := hb _ (hB hu)
  have hbv := hb _ (hB hv)
  refine ⟨u,hB hu,v,hB hv,huv,?_⟩
  intro M
  obtain ⟨x,hx,he⟩ := hbl M (3-u)
  have hp := (he u (by omega) (by omega)).mpr hu
  have hq := (he v (by omega) (by omega)).mpr hv
  obtain ⟨a,ha⟩ := predecessor hp (by omega)
  have hap := ha.2.2.1
  refine ⟨a,x+u,x+v,ha,⟨hp,hq,by omega,?_⟩,?_,by omega⟩
  · intro z hz1 hz2 hz
    have hmem := (he (z-x) (by omega) (by omega)).mp (by rwa [show x+(z-x)=z by omega])
    have := (hfirst _ hmem).2 (by omega)
    omega
  · by_contra! hsmall
    have hmem := (he (a-x) (by omega) (by omega)).mp (by
      rw [show x+(a-x)=a by omega]
      exact ha.1)
    have := (hfirst _ hmem).1
    omega



end PrimeGaps
end

theorem solution : ∀ {k : ℕ}, PrimeGaps.DHL k → PrimeGaps.Meets k PrimeGaps.PreGap := @PrimeGaps.meets_of_DHL
