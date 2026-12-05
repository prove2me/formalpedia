-- Prove2me | solution 1 for WeilConjectures.Etale.HL.hcLerayModel_gen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:49:40.771191+00:00
-- url     : https://prove2.me/submissions/0173f3dc-fe28-4581-887a-bfcd154971cd

import Mathlib
import Theorems.hex_6c.hex_72.Thm_WeilConjectures_Etale_HL_hcMap_eq_zero_of_lerayModel
import Theorems.hex_26.hex_5c.Thm_WeilConjectures_Etale_HL_lerayModel_truncation_steps

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HL.hcLerayModel_gen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.FundSucc (hcLerayH)


attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

open WeilConjectures WeilConjectures.Etale WeilConjectures.Etale.HL in

/-- A Leray model for compactly supported cohomology of generators -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) (i : Zc ⟶ Xb)
    [IsClosedImmersion i] [IsProper g] (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K g)
    [SmoothOfRelativeDimension (d + 1) (jCompl i ≫ g)]
    (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j]
    (W : Scheme.{0}) (h : W ⟶ V) [IsOpenImmersion h] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) (e : W ⟶ D.X) [IsOpenImmersion e]
    (q : Spec (.of B) ⟶ Spec (.of K)) [IsAffine W]
    (hfac : e ≫ D.f ≫ q = h ≫ j ≫ jCompl i ≫ g)
    {Sb Zs : Scheme.{0}} (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    [IsProper gS] (hprojS : WeilConjectures.TraceFormula.Additivity.LocallyProjective K gS)
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] (heS : eS ≫ jCompl iS ≫ gS = q) :
    ∃ E : SmallEtaleAbelianSheaf W ⥤ DerivedCategory (SmallEtaleAbelianSheaf Sb),
      (∀ {W' : Scheme.{0}} (m : W' ⟶ W) [Etale m] (ν r : ℕ),
        (hcLerayH Sb r).map (E.map (shriekGenMap ℓ (𝟙 W) m ν)) = 0 →
          hcMap i (shriekGenMap ℓ (h ≫ j) m ν) r = 0) ∧
      (∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
        (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
          (∀ p, p + 2 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 2).map ψ)) p = 0) →
            (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncGT 1).map
              ((DerivedCategory.TStructure.t.truncGT 0).map (E.map ψ))) = 0) ∧
      (∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
        (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
          (∀ p, p + 1 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 1).map ψ)) p = 0) →
            (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncLE 1).map
              ((DerivedCategory.TStructure.t.truncGT 0).map (E.map ψ))) = 0) ∧
      (∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
        (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
          (∀ p, p + 0 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 0).map ψ)) p = 0) →
            (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncLE 0).map (E.map ψ)) = 0) := by
  exact ⟨_, fun m _ ν r ↦ WeilConjectures.Etale.HL.hcMap_eq_zero_of_lerayModel ℓ d g i hproj V j W h B
      D e q hfac gS iS hprojS eS heS m ν r,
    fun ψ hF hG r ↦
      (WeilConjectures.Etale.HL.lerayModel_truncation_steps ℓ hℓ D e iS eS ψ hF hG r).1,
    fun ψ hF hG r ↦
      (WeilConjectures.Etale.HL.lerayModel_truncation_steps ℓ hℓ D e iS eS ψ hF hG r).2.1,
    fun ψ hF hG r ↦
      (WeilConjectures.Etale.HL.lerayModel_truncation_steps ℓ hℓ D e iS eS ψ hF hG r).2.2⟩
end

end
