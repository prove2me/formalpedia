-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.length_quotient_span_eq_sum_multiplicity_mul_inertiaDeg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:15.54797+00:00
-- url     : https://prove2.me/submissions/e83e5a40-75c3-4d96-bcaa-aad7bc5a2321

import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.length_quotient_span_eq_sum_multiplicity_mul_inertiaDeg`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.factorsEquivHeightOneDivisors WeilConjectures.PoincareDuality.TraceFK.heightOneEquivPrimesOverDVR from Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

noncomputable section

open scoped WithZero

namespace WeilConjectures.PoincareDuality.TraceFK
open private factorsEquivHeightOneDivisors heightOneEquivPrimesOverDVR from Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

open Ideal IsDedekindDomain IsLocalRing Module

/-- Length of a principal quotient of a finite Dedekind algebra over a DVR -/
theorem _root_.solution
    {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    (x : B) (hx : x ≠ 0) :
    Module.length A (B ⧸ (Ideal.span {x} : Ideal B).restrictScalars A) =
      ∑ᶠ q : HeightOneSpectrum B,
        (multiplicity q.asIdeal (Ideal.span {x}) : ℕ∞) * q.asIdeal.inertiaDeg A := by
  classical
  let I : Ideal B := Ideal.span {x}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  let e := factorsEquivHeightOneDivisors I hI
  let : Fintype (HeightOneSpectrum B) :=
    Fintype.ofEquiv ((maximalIdeal A).primesOver B)
      (heightOneEquivPrimesOverDVR A B).symm
  rw [finsum_eq_sum_of_fintype]
  rw [length_quotient_span_eq_sum_factors_mul_inertiaDeg x hx]
  change (∑ P : (UniqueFactorizationMonoid.factors I).toFinset,
      (Multiset.count P.1 (UniqueFactorizationMonoid.factors I) : ℕ∞) *
        ((e P).1.asIdeal.inertiaDeg A)) =
    ∑ q : HeightOneSpectrum B,
      (multiplicity q.asIdeal I : ℕ∞) * q.asIdeal.inertiaDeg A
  have hsupport :
      ∑ q : {q : HeightOneSpectrum B // q.asIdeal ∣ I},
          (multiplicity q.1.asIdeal I : ℕ∞) * q.1.asIdeal.inertiaDeg A =
        ∑ P : (UniqueFactorizationMonoid.factors I).toFinset,
          (Multiset.count P.1 (UniqueFactorizationMonoid.factors I) : ℕ∞) *
            ((e P).1.asIdeal.inertiaDeg A) := by
    rw [Fintype.sum_equiv e.symm]
    intro q
    congr 2
    calc
      multiplicity q.1.asIdeal I =
          Multiset.count q.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors I) :=
        (IsDedekindDomain.HeightOneSpectrum.count_normalizedFactors_eq_multiplicity
          hI q.1).symm
      _ = Multiset.count q.1.asIdeal (UniqueFactorizationMonoid.factors I) := by
        rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
      _ = Multiset.count (e.symm q).1 (UniqueFactorizationMonoid.factors I) := by
        rfl
  rw [← hsupport, ← Fintype.sum_subtype_add_sum_subtype
    (fun q : HeightOneSpectrum B ↦ q.asIdeal ∣ I)
    (fun q ↦ (multiplicity q.asIdeal I : ℕ∞) * q.asIdeal.inertiaDeg A)]
  suffices ∑ q : {q : HeightOneSpectrum B // ¬q.asIdeal ∣ I},
      (multiplicity q.1.asIdeal I : ℕ∞) * q.1.asIdeal.inertiaDeg A = 0 by
    simp [this]
  apply Finset.sum_eq_zero
  intro q _
  have hzero : multiplicity q.1.asIdeal I = 0 := by
    exact Nat.eq_zero_of_not_pos (fun hpos ↦
      q.2 (dvd_iff_multiplicity_pos.mp hpos))
  simp [hzero]

end WeilConjectures.PoincareDuality.TraceFK
end

end
