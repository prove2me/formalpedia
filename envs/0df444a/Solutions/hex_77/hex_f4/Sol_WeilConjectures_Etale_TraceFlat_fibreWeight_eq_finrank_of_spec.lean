-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.fibreWeight_eq_finrank_of_spec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:11:56.494656+00:00
-- url     : https://prove2.me/submissions/b80013d0-34a9-40c5-92ec-15b43e1142b8

import Mathlib
import Definitions.hex_71.hex_04.Def_WeilConjectures_Etale_TraceFlatIntrinsicHeavy
import Theorems.hex_4a.hex_db.Thm_WeilConjectures_Etale_TraceFlat_exists_singleton_fibre_open
import Theorems.hex_74.hex_28.Thm_WeilConjectures_Etale_TraceFlat_geometricFibrePoints_apply_default

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.fibreWeight_eq_finrank_of_spec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale.TraceFlat

set_option backward.isDefEq.respectTransparency.types false in

/-- The fibre weight is the length of the fibre local ring in any affine model -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (t : FibPt f s)
    {B : CommRingCat.{0}} (ψ : CommRingCat.of K ⟶ B) (hfin : ψ.hom.Finite)
    (e : pullback s f ≅ Spec B) (he : e.hom ≫ Spec.map ψ = pullback.fst s f) :
    letI : Algebra K B := ψ.hom.toAlgebra
    Module.finrank K (Localization.AtPrime ((geometricLift f s t ≫ e.hom) default).asIdeal) =
      fibreWeight f s t := by
  let : Algebra K B := ψ.hom.toAlgebra
  let : Module.Finite K B := hfin
  obtain ⟨P, i, hi, hr⟩ := exists_singleton_fibre_open f s t
  let : IsOpenImmersion i := hi
  have hpoint := geometricFibrePoints_apply_default f s ψ hfin e he t
  calc
    _ = pointWeight (geometricFibrePoints f s ψ e he t) :=
      congrArg (fun p : PrimeSpectrum B ↦ Module.finrank K (Localization.AtPrime p.asIdeal))
        hpoint.symm
    _ = (i ≫ pullback.fst s f).finrank default :=
      modelWeight_eq_singleton_rank f s ψ hfin e he i t hr
    _ = _ := (fibreWeight_eq_singleton_rank f s i t hr).symm

end WeilConjectures.Etale.TraceFlat
end

end
