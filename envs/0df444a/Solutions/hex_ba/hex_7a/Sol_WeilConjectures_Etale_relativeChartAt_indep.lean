-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_indep
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:29:31.219357+00:00
-- url     : https://prove2.me/submissions/6d01dc12-8048-47db-8a5f-5b02d4ee9959

import Mathlib
import Theorems.hex_61.hex_2e.Thm_WeilConjectures_Etale_relativeChartAt_indep_field
import Theorems.hex_c3.hex_8c.Thm_WeilConjectures_Etale_relativeChartAt_indep_of_field
import Theorems.hex_4a.hex_88.Thm_WeilConjectures_Etale_relativeChartAt_indep_zero

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_indep`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The chart trace of a smooth scheme over a finitely generated algebra does not depend on the chart -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {f : X ⟶ Spec (.of A)} [SmoothOfRelativeDimension d f]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (hv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (au : Model u) [IsFinite au.p] (hau : LocallyProjective K au.p)
    (av : Model v) [IsFinite av.p] (hav : LocallyProjective K av.p)
    (C C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p) (hC' : LocallyProjective K C'.p)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ A d u au hau C hC hu c hc = relativeChartAt ℓ hℓ A d v av hav C' hC' hv c hc := by
  cases d with
  | zero => exact relativeChartAt_indep_zero ℓ hℓ A u v hu hv au hau av hav C C' hC hC' c hc
  | succ n =>
    exact relativeChartAt_indep_of_field ℓ hℓ A (n + 1) (relativeChartAt_indep_field ℓ hℓ n)
      u v hu hv au hau av hav C C' hC hC' c hc

end WeilConjectures.Etale
end

end
