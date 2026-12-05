-- Prove2me | solution 1 for WeilConjectures.Etale.RST310.trace_bc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:04:49.575172+00:00
-- url     : https://prove2.me/submissions/d8006840-986c-4a04-909c-6421f6b60a0c

import Mathlib
import Definitions.hex_43.hex_29.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy1
import Theorems.hex_49.hex_59.Thm_WeilConjectures_Etale_affineLineRelativeTraceIso_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RST310.trace_bc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

namespace RST310

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace of the affine line commutes with base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →+* A')
    {g' : P1 A' ⟶ P1 A} {uA : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJ : IsPullback uA (P1.ιU A') (P1.ιU A) g')
    (hP : IsPullback g' (P1.π A') (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (ν : ℕ) {ζ : A} {ζ' : A'} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    (hζ' : ζ' ^ (ℓ ^ (ν + 1)) = 1)
    (hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ' ^ k - 1))
    (hroot : φ ζ = ζ') :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        (affineLineTraceLevel ℓ K hℓ A ν hζ hu).hom ≫
        (constIso (Spec.map (CommRingCat.ofHom φ)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      ((higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2).app
          ((CurveTr.Dsh ℓ (Spec (.of (Polynomial A)))).obj ν) ≫
        (RfShriek.higher (P1.ιU A') (P1.π A') 2).map
          (constIso uA ((CurveTr.Lseq ℓ).obj ν)).hom) ≫
        (affineLineTraceLevel ℓ K hℓ A' ν hζ' hu').hom := by
  have h0 := affineLineRelativeTraceIso_baseChange K φ hJ hP (ℓ ^ (ν + 1)) hζ hu hζ' hu' hroot
    (isUnit_natCast (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) _
      (natCast_pow_ne_zero ℓ hℓ (ν + 1)))
    (isUnit_natCast (P1.π A' ≫ Spec.map (CommRingCat.ofHom (algebraMap K A'))) _
      (natCast_pow_ne_zero ℓ hℓ (ν + 1)))
    (by simpa only [map_natCast] using
      (isUnit_iff_ne_zero.2 (natCast_pow_ne_zero ℓ hℓ (ν + 1))).map (algebraMap K A))
    (by simpa only [map_natCast] using
      (isUnit_iff_ne_zero.2 (natCast_pow_ne_zero ℓ hℓ (ν + 1))).map (algebraMap K A'))
  have h1 : (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        (affineLineTraceLevel ℓ K hℓ A ν hζ hu).hom ≫
        (constIso (Spec.map (CommRingCat.ofHom φ)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2).app
          ((CurveTr.Dsh ℓ (Spec (.of (Polynomial A)))).obj ν) ≫
        (RfShriek.higher (P1.ιU A') (P1.π A') 2).map
          (constIso uA ((CurveTr.Lseq ℓ).obj ν)).hom ≫
        (affineLineTraceLevel ℓ K hℓ A' ν hζ' hu').hom := h0
  rw [Category.assoc]
  exact h1

end RST310

open RST310

end WeilConjectures.Etale
end

end
