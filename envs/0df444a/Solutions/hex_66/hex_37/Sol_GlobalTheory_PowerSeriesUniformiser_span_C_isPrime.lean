-- Prove2me | solution 1 for GlobalTheory.PowerSeriesUniformiser.span_C_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:34:52.707683+00:00
-- url     : https://prove2.me/submissions/4ea752d2-78e1-4eea-bd3b-cdb89eff767e

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
set_option autoImplicit false


theorem solution {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {ϖ : A}
    (hϖ : Irreducible ϖ) : (Ideal.span {(PowerSeries.C ϖ : PowerSeries A)}).IsPrime := by
  let I : Ideal A := Ideal.span {ϖ}
  have : I.IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ.prime
  let f := PowerSeries.map (Ideal.Quotient.mk I)
  have he : Ideal.span {(PowerSeries.C ϖ : PowerSeries A)} = RingHom.ker f := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      have hzero : Ideal.Quotient.mk I ϖ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      change PowerSeries.map (Ideal.Quotient.mk I) (PowerSeries.C ϖ) = 0
      rw [PowerSeries.map_C, hzero, map_zero]
    · intro g hg
      rw [RingHom.mem_ker] at hg
      have hc : ∀ n : ℕ, ϖ ∣ PowerSeries.coeff n g := by
        intro n
        have h := congrArg (PowerSeries.coeff n) hg
        change PowerSeries.coeff n (PowerSeries.map (Ideal.Quotient.mk I) g) = _ at h
        rw [PowerSeries.coeff_map, map_zero] at h
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
      choose a ha using hc
      rw [Ideal.mem_span_singleton]
      refine ⟨PowerSeries.mk a, ?_⟩
      ext n
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ha]
  rw [he]
  exact RingHom.ker_isPrime _
