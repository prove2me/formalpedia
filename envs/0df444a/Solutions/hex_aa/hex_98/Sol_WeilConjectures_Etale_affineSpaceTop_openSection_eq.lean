-- Prove2me | solution 1 for WeilConjectures.Etale.affineSpaceTop_openSection_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T06:50:54.084212+00:00
-- url     : https://prove2.me/submissions/ab376db1-d910-4527-94cb-3f1abf238b2e

import Mathlib
import Theorems.hex_1e.hex_11.Thm_WeilConjectures_Etale_higherShriek_openSection_hom_ext
import Theorems.hex_ef.hex_28.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_restrict_open
import Theorems.hex_09.hex_e4.Thm_WeilConjectures_Etale_secondOpenCorner_pullback_read

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineSpaceTop_openSection_eq`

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

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Two readings of the affine trace on an open section agree -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A' : Type} [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A']
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (e : ℕ)
    (χ : A' →ₐ[K] B)
    (σ : Spec (.of B) ⟶ Spec (.of A')) [IsOpenImmersion σ]
    (hσ : Spec.map (CommRingCat.ofHom χ.toRingHom) = σ)
    (σ' : Spec (.of (MvPolynomial (Fin e) B)) ⟶ Spec (.of (MvPolynomial (Fin e) A'))) [IsOpenImmersion σ']
    (hσ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) χ.toRingHom)) = σ')
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) B)))]
    [IsLocallyNoetherian (Spec (.of A'))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A')))]
    (w : Spec (.of A') ⟶ Spec (.of K))
    (hS : IsUnit (ℓ : Γ(Spec (.of A'), ⊤)))
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p) [LocallyOfFiniteType (C'.p ≫ w)]
    [LocallyOfFiniteType (𝟙 (Spec (.of A')) ≫ w)]
    (C'σ : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin e) B)))))
    (hC'σ : LocallyProjective K C'σ.p) {vσ : C'σ.P ⟶ C'.P}
    (hJσ : IsPullback σ' C'σ.j C'.j vσ) (hPσ : IsPullback vσ C'σ.p C'.p σ)
    (hJ' : IsPullback (𝟙 _) C'σ.j (σ' ≫ C'.j) vσ)
    (hι : LocallyProjective K (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))))
    (hdc : ∀ s : Spec (.of A'), topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {s}) ≤ (e + 0 : ℕ))
    (h₁ : (σ' ≫ C'.j) ≫ C'.p = ((σ' ≫ 𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) ≫ C'.j) ≫ C'.p)
    [∀ x, ((lerayShriekAb σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A'))))).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (hσ1 : LocallyProjective K (𝟙 (Spec (.of A'))))
    (h₄ : (σ' ≫ C'.j) ≫ C'.p = ((C'σ.j ≫ C'σ.p) ≫ σ) ≫ 𝟙 (Spec (.of A')))
    (he₂ : ∀ s : Spec (.of A'), topologicalKrullDim ↥((σ ≫ 𝟙 (Spec (.of A'))).base ⁻¹' {s}) ≤ (0 : ℕ))
    [∀ x, ((lerayShriekAb C'σ.j C'σ.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ν : ℕ)
    (E : CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher (σ' ≫ C'.j) C'.p (2 * e) ≅
      CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙
        RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) 0 ⋙ RfShriek.higher C'.j C'.p (2 * e))
    (hE : E = (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A')))
      (σ' ≫ C'.j) C'.p C'.j C'.p σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) hC' hC' hι h₁ (e + 0) 0 ℓ hdc hS
      (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))))
      (constantLevelComplex_isLevel ℓ (Spec (.of (MvPolynomial (Fin e) B))))
      (fun x b => constantLevelShriek_isPrimary ℓ σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) x b))) :
    E.hom.app ν ≫ (RfShriek.higher C'.j C'.p (2 * e)).map ((openCounitLevels ℓ σ').app ν) ≫
        (relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom.app ν =
      (eqToHom (congrArg (fun n ↦ CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙
            RfShriek.higher (σ' ≫ C'.j) C'.p n) (by omega : 2 * e = 2 * (0 + e))) ≫
          (lerayShriekCorner w (σ' ≫ C'.j) C'.p σ (𝟙 (Spec (.of A'))) C'σ.j C'σ.p hC' hσ1 hC'σ h₄ 0 e ℓ
            he₂ hS (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))))
            (constantLevelComplex_isLevel ℓ (Spec (.of (MvPolynomial (Fin e) B))))
            (fun x b => constantLevelShriek_isPrimary ℓ C'σ.j C'σ.p x b)).hom).app ν ≫
        (RfShriek.higher σ (𝟙 (Spec (.of A'))) (2 * 0)).map
          ((relativeAffineSpaceTop ℓ hℓ B e C'σ hC'σ).hom.app ν) ≫
        (openCounitLevels ℓ σ).app ν := by
  have hX := relativeAffineSpaceTop_restrict_open ℓ hℓ e χ σ hσ σ' hσ' hS C' hC' C'σ hC'σ hJσ hPσ hJ' hι hdc h₁
    ν E hE
  have hY := secondOpenCorner_pullback_read ℓ hℓ e χ σ hσ σ' hσ' w hS C' hC' C'σ hC'σ hJσ hPσ hJ' hσ1 h₄ he₂ ν
  have h := (cancel_mono (constIso σ ((CurveTr.Lseq ℓ).obj ν)).hom).1 (hX.trans hY.symm)
  exact higherShriek_openSection_hom_ext σ
    ((eqToIso (congrArg (fun n ↦ CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙
            RfShriek.higher (σ' ≫ C'.j) C'.p n) (by omega : 2 * e = 2 * (0 + e))) ≪≫
          lerayShriekCorner w (σ' ≫ C'.j) C'.p σ (𝟙 (Spec (.of A'))) C'σ.j C'σ.p hC' hσ1 hC'σ h₄ 0 e ℓ
            he₂ hS (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))))
            (constantLevelComplex_isLevel ℓ (Spec (.of (MvPolynomial (Fin e) B))))
            (fun x b => constantLevelShriek_isPrimary ℓ C'σ.j C'σ.p x b)).app ν) _ _ h

end WeilConjectures.Etale
end

end
