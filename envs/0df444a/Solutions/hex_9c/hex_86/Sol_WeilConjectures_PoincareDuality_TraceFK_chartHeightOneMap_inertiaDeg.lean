-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartHeightOneMap_inertiaDeg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:47:20.416171+00:00
-- url     : https://prove2.me/submissions/bd23e6df-201c-440e-a270-69950d55b3c7

import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.AtPrime.Extension
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Definitions.hex_1e.hex_df.Def_WeilConjectures_PoincareDuality_TraceFKChartNormLocalPrimesOver

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartHeightOneMap_inertiaDeg`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Ideal IsDedekindDomain IsLocalRing
open scoped nonZeroDivisors

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B T : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  (p : HeightOneSpectrum A)

variable [CommRing T] [IsDedekindDomain T] [Algebra B T]
  [IsLocalization (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl) T]

variable {Aₚ : Type*} [CommRing Aₚ] [Algebra A Aₚ]
  [IsLocalization.AtPrime Aₚ p.asIdeal] [IsLocalRing Aₚ]
  [Algebra Aₚ T] [Algebra A T] [IsScalarTower A B T] [IsScalarTower A Aₚ T]

/-- Inertia degrees are unchanged by localization -/
theorem _root_.solution
    (hM : Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl ≤ B⁰)
    (q : HeightOneSpectrum B) (hq : q.asIdeal.LiesOver p.asIdeal) :
    (chartHeightOneMap (T := T) (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl)
      hM q ((chartPrimeCompl_disjoint_iff p q).mpr hq)).asIdeal.inertiaDeg Aₚ =
        q.asIdeal.inertiaDeg A := by
  let Q : HeightOneSpectrum T :=
    chartHeightOneMap (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl)
      hM q ((chartPrimeCompl_disjoint_iff p q).mpr hq)
  have : p.asIdeal.IsMaximal := p.isMaximal
  have : q.asIdeal.IsMaximal := q.isMaximal
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  have hL : (q.asIdeal.map (algebraMap B T)).LiesOver (maximalIdeal Aₚ) :=
    IsLocalization.AtPrime.liesOver_map_of_liesOver p.asIdeal Aₚ T q.asIdeal
  have : Q.asIdeal.LiesOver (maximalIdeal Aₚ) := hL
  change Q.asIdeal.inertiaDeg Aₚ = q.asIdeal.inertiaDeg A
  rw [← Ideal.inertiaDeg'_eq_inertiaDeg (maximalIdeal Aₚ) Q.asIdeal,
    ← Ideal.inertiaDeg'_eq_inertiaDeg p.asIdeal q.asIdeal]
  exact IsLocalization.AtPrime.inertiaDeg_map_eq_inertiaDeg p.asIdeal Aₚ T q.asIdeal

end WeilConjectures.PoincareDuality.TraceFK
end

end
