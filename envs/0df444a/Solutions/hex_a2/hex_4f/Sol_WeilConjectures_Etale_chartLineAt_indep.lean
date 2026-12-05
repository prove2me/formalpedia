-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_indep
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T00:03:06.77297+00:00
-- url     : https://prove2.me/submissions/e232b8b0-1ac8-4e6b-9339-5686541eab8e

import Mathlib
import Theorems.hex_79.hex_71.Thm_WeilConjectures_Etale_chartData_fibre
import Theorems.hex_aa.hex_5d.Thm_WeilConjectures_Etale_chartLineAt_baseChange
import Theorems.hex_24.hex_ca.Thm_WeilConjectures_Etale_chartLineAt_indep_field
import Theorems.hex_33.hex_31.Thm_WeilConjectures_Etale_eq_of_pullback_rationalPoints
import Theorems.hex_1e.hex_2e.Thm_WeilConjectures_Etale_exists_algHom_of_section

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_indep`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The line chart trace does not depend on the chart (Lemma 1.1.7) -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0)
    (B : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (Polynomial B))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {x : X ⟶ Spec (.of B)} (hu : u ≫ (P1.ιU B ≫ P1.π B) = x) (hv : v ≫ (P1.ιU B ≫ P1.π B) = x)
    (au : Model u) [IsFinite au.p] (hau : LocallyProjective K au.p)
    (av : Model v) [IsFinite av.p] (hav : LocallyProjective K av.p)
    (c : Model x) (hc : LocallyProjective K c.p) :
    chartLineAt ℓ hℓ B u au hau hu c hc = chartLineAt ℓ hℓ B v av hav hv c hc := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine NatTrans.ext (funext fun ν ↦ ?_)
  apply eq_of_pullback_rationalPoints (Spec.map (CommRingCat.ofHom (algebraMap K B)))
  intro x hx
  obtain ⟨φ, rfl⟩ := exists_algHom_of_section x hx
  obtain ⟨g', hJ, hP, Xs, vX, us, vs, xs, aus, avs, cs, vPu, vPv, vPc, hN, h1, h2, h3, h4, h5, h6,
    hfu, hpu, hfv, hpv, hpc, hsu, hsv, hJu, hPu, hJv, hPv, hJc, hPc⟩ := chartData_fibre φ u v hu hv au av c hc
  have hU := chartLineAt_baseChange ℓ hℓ φ u au hau hu c hc us aus hpu hsu cs hpc hJu hPu hJ hP hJc hPc ν
  have hV := chartLineAt_baseChange ℓ hℓ φ v av hav hv c hc vs avs hpv hsv cs hpc hJv hPv hJ hP hJc hPc ν
  have hK := chartLineAt_indep_field ℓ hℓ us vs hsu hsv aus hpu avs hpv cs hpc
  rw [hK] at hU
  exact (cancel_mono _).mp (hU.trans hV.symm)

end WeilConjectures.Etale
end

end
