-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_autTransport
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:44:22.699463+00:00
-- url     : https://prove2.me/submissions/a91a29a3-db9b-4c08-8a33-fd004f671433

import Mathlib
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
import Theorems.hex_e8.hex_2a.Thm_WeilConjectures_Etale_relativeChartTopLevels_autTransport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_autTransport`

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

/-- Transport of the chart trace along an automorphism of affine space (indexed form) -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (e : Spec (.of (MvPolynomial (Fin d) A)) ≅ Spec (.of (MvPolynomial (Fin d) A)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))
    (hδ : traceDefect ℓ hℓ A d C hC e he = 𝟙 _)
    [IsFinite (a.p ≫ e.hom)] (ha' : LocallyProjective K (a.p ≫ e.hom))
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f) (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ A d (u ≫ e.hom)
        ⟨a.P, a.j, a.p ≫ e.hom, by rw [← Category.assoc, a.fac]⟩ ha' C hC
        (by rw [Category.assoc, he, hf]) c hc =
      relativeChartAt ℓ hℓ A d u a ha (modelPrecomp C e he) hC hf c hc := by
  subst hf
  exact relativeChartTopLevels_autTransport ℓ hℓ A d u a ha C hC c hc e he hδ ha'

end WeilConjectures.Etale
end

end
