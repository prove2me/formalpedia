-- Prove2me | solution 1 for WeilConjectures.Etale.relativeAffineTopStep_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:43:47.168162+00:00
-- url     : https://prove2.me/submissions/5818345e-6f38-4477-b8f0-bd55083a5aee

import Mathlib
import Definitions.hex_16.hex_c6.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStepHeavy
import Theorems.hex_a0.hex_a4.Thm_WeilConjectures_Etale_affineLineTop_baseChange
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app
import Theorems.hex_94.hex_37.Thm_WeilConjectures_Etale_higherShriekBaseChange_naturality
import Theorems.hex_b3.hex_6d.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeAffineTopStep_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (relativeAffineTopStep lerayNativeLevelsNatIso affineLineTop)
open WeilConjectures.PoincareDuality (CurveTr.Dsh CurveTr.Lseq)

namespace WeilConjectures.Etale.BC7t

private theorem step_abstract {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    (V : 𝒞 ⥤ 𝒟) (R' : ℰ ⥤ 𝒟) {c0 c1 c2 : 𝒞} {d0 : 𝒟} {e0 e1 e2 e3 : ℰ}
    {E : c0 ⟶ c1} {RTr : c1 ⟶ c2} {a1 : V.obj c1 ⟶ R'.obj e0} {a2 : V.obj c2 ⟶ R'.obj e1}
    {L : e0 ⟶ e2} {vTr : e0 ⟶ e1} {cY : e1 ⟶ e3} {Tr' : e2 ⟶ e3}
    {Lj : V.obj c0 ⟶ d0} {E' : d0 ⟶ R'.obj e2}
    (hE5 : V.map E ≫ a1 ≫ R'.map L = Lj ≫ E') (hNat : V.map RTr ≫ a2 = a1 ≫ R'.map vTr)
    (hB4 : vTr ≫ cY = L ≫ Tr') :
    V.map (E ≫ RTr) ≫ a2 ≫ R'.map cY = Lj ≫ E' ≫ R'.map Tr' := by
  have h2 : R'.map vTr ≫ R'.map cY = R'.map L ≫ R'.map Tr' := by
    rw [← R'.map_comp, hB4, R'.map_comp]
  rw [V.map_comp, Category.assoc, reassoc_of% hNat, h2, reassoc_of% hE5]

private lemma fibreDimension_le {X Y : Scheme.{0}} (f : X ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d f] (y : Y) :
    topologicalKrullDim ↥(f.base ⁻¹' {y}) ≤ d := by
  by_cases h : (f.base ⁻¹' {y}).Nonempty
  · exact le_of_eq
      (SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f d y h)
  · have : IsEmpty (TopologicalSpace.IrreducibleCloseds ↥(f.base ⁻¹' {y})) :=
      ⟨fun T ↦ by
        obtain ⟨x, _⟩ := T.isIrreducible'.nonempty
        exact h ⟨x.val, x.property⟩⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le

set_option backward.isDefEq.respectTransparency.types false in

private theorem step_hom_app (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (B : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {P Q : Scheme.{0}}
    (j : Spec (.of (Polynomial B)) ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of A)) [IsProper p]
    (k : Spec (.of B) ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ Spec (.of A)) [IsProper q]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q)
    (h : j ≫ p = ((P1.ιU B ≫ P1.π B) ≫ k) ≫ q) (d : ℕ) [SmoothOfRelativeDimension d (k ≫ q)]
    [LocallyOfFiniteType (p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (q ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [TopologicalSpace.NoetherianSpace (Spec (.of (Polynomial B)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of B))]
    [SmoothOfRelativeDimension 1 (P1.ιU B ≫ P1.π B)]
    (hr : LocallyProjective K (P1.π B)) (hY : IsUnit (ℓ : Γ(Spec (.of B), ⊤)))
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤))) (ν : ℕ) :
    (relativeAffineTopStep ℓ hℓ A B j p k q hp hq h d).hom.app ν =
      (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) j p k q
          (P1.ιU B) (P1.π B) hp hq hr h d 1 ℓ (fibreDimension_le (k ≫ q) d)
          (fibreDimension_le (P1.ιU B ≫ P1.π B) 1) hY hS).hom.app ν ≫
        (RfShriek.higher k q (2 * d)).map ((affineLineTop ℓ hℓ B).hom.app ν) := by
  simp only [relativeAffineTopStep, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Category.id_comp]

end WeilConjectures.Etale.BC7t

namespace WeilConjectures.Etale

open BC7t

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- The inductive step of the top trace commutes with base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A A' B B' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A']
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing B'] [Algebra K B'] [Algebra.FiniteType K B'] (φB : B →ₐ[K] B')
    {P Q P' Q' : Scheme.{0}}
    (j : Spec (.of (Polynomial B)) ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of A)) [IsProper p]
    (k : Spec (.of B) ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ Spec (.of A)) [IsProper q]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q)
    (h : j ≫ p = ((P1.ιU B ≫ P1.π B) ≫ k) ≫ q)
    (j' : Spec (.of (Polynomial B')) ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ Spec (.of A'))
    [IsProper p'] (k' : Spec (.of B') ⟶ Q') [IsOpenImmersion k'] (q' : Q' ⟶ Spec (.of A'))
    [IsProper q'] (hp' : LocallyProjective K p') (hq' : LocallyProjective K q')
    (h' : j' ≫ p' = ((P1.ιU B' ≫ P1.π B') ≫ k') ≫ q')
    (d : ℕ) [SmoothOfRelativeDimension d (k ≫ q)] [SmoothOfRelativeDimension d (k' ≫ q')]
    {uX : Spec (.of (Polynomial B')) ⟶ Spec (.of (Polynomial B))} {g' : P1 B' ⟶ P1 B}
    {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vS : Spec (.of A') ⟶ Spec (.of A)}
    (hJ : IsPullback uX j' j vP) (hP : IsPullback vP p' p vS)
    (hK : IsPullback (Spec.map (CommRingCat.ofHom φB.toRingHom)) k' k vQ)
    (hQ : IsPullback vQ q' q vS)
    (hI : IsPullback uX (P1.ιU B') (P1.ιU B) g')
    (hR : IsPullback g' (P1.π B') (P1.π B) (Spec.map (CommRingCat.ofHom φB.toRingHom)))
    (ν : ℕ) :
    (smallEtalePullback vS).map ((relativeAffineTopStep ℓ hℓ A B j p k q hp hq h d).hom.app ν) ≫
        (higherShriekBaseChangeLevels ℓ k q k' q' hK hQ (2 * d)).app ν =
      (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP (2 * (d + 1))).app ν ≫
        (relativeAffineTopStep ℓ hℓ A' B' j' p' k' q' hp' hq' h' d).hom.app ν := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  haveI : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing K A'
  haveI : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing K B'
  haveI hw : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI hw' : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A'))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hr : LocallyProjective K (P1.π B) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K B (Iso.refl (Spec (.of B)))
  have hr' : LocallyProjective K (P1.π B') := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K B' (Iso.refl (Spec (.of B')))
  haveI : SmoothOfRelativeDimension 1 (P1.ιU B ≫ P1.π B) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU B ≫ P1.π B))
  haveI : SmoothOfRelativeDimension 1 (P1.ιU B' ≫ P1.π B') := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU B' ≫ P1.π B'))
  have hY : IsUnit (ℓ : Γ(Spec (.of B), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K B))) ℓ hℓ
  have hY' : IsUnit (ℓ : Γ(Spec (.of B'), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K B'))) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hS' : IsUnit (ℓ : Γ(Spec (.of A'), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A'))) ℓ hℓ
  have hE5 := lerayNativeLevelsNatIso_baseChange
    (Spec.map (CommRingCat.ofHom (algebraMap K A))) (Spec.map (CommRingCat.ofHom (algebraMap K A')))
    hp hq hr h hp' hq' hr' h' hJ hP hK hQ hI hR d 1 ℓ
    (fibreDimension_le (k ≫ q) d) (fibreDimension_le (k' ≫ q') d)
    (fibreDimension_le (P1.ιU B ≫ P1.π B) 1) (fibreDimension_le (P1.ιU B' ≫ P1.π B') 1)
    hY hY' hS hS' _ rfl _ rfl ν
  have hNat : (smallEtalePullback vS).map
        ((RfShriek.higher k q (2 * d)).map ((affineLineTop ℓ hℓ B).hom.app ν)) ≫
      (higherShriekBaseChange k q k' q' hK hQ (2 * d)).app ((CurveTr.Dsh ℓ (Spec (.of B))).obj ν) =
        (higherShriekBaseChange k q k' q' hK hQ (2 * d)).app
            ((RfShriek.higher (P1.ιU B) (P1.π B) (2 * 1)).obj
              ((CurveTr.Dsh ℓ (Spec (.of (Polynomial B)))).obj ν)) ≫
          (RfShriek.higher k' q' (2 * d)).map
            ((smallEtalePullback (Spec.map (CommRingCat.ofHom φB.toRingHom))).map
              ((affineLineTop ℓ hℓ B).hom.app ν)) :=
    higherShriekBaseChange_naturality k q k' q' hK hQ (2 * d) ((affineLineTop ℓ hℓ B).hom.app ν)
  have hB4 : (smallEtalePullback (Spec.map (CommRingCat.ofHom φB.toRingHom))).map
        ((affineLineTop ℓ hℓ B).hom.app ν) ≫
      (constIso (Spec.map (CommRingCat.ofHom φB.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom =
        (higherShriekBaseChangeLevels ℓ (P1.ιU B) (P1.π B) (P1.ιU B') (P1.π B') hI hR (2 * 1)).app ν ≫
          (affineLineTop ℓ hℓ B').hom.app ν :=
    affineLineTop_baseChange ℓ hℓ φB hI hR ν
  rw [step_hom_app ℓ hℓ A B j p k q hp hq h d hr hY hS ν,
    step_hom_app ℓ hℓ A' B' j' p' k' q' hp' hq' h' d hr' hY' hS' ν,
    higherShriekBaseChangeLevels_app]
  exact step_abstract (smallEtalePullback vS) (RfShriek.higher k' q' (2 * d)) hE5 hNat hB4

end WeilConjectures.Etale
end

end
