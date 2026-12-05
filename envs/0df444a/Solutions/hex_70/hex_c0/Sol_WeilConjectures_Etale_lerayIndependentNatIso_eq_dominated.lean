-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_eq_dominated
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:11:26.185668+00:00
-- url     : https://prove2.me/submissions/d9f2a4f7-7221-4ce8-8590-8f2d60aca6f9

import Mathlib
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed
import Theorems.hex_55.hex_78.Thm_WeilConjectures_Etale_lerayDominatedNatIso_cocycle
import Theorems.hex_69.hex_6a.Thm_WeilConjectures_Etale_lerayIndependentNatIso_eq_of_dominating

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_eq_dominated`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayDominatedNatIso LerayLevelDiagram lerayIndependentNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

namespace BC_L1r

private theorem idem_abs {𝒞 : Type*} [Category* 𝒞] {O0 O1 O2 RelativeModel : 𝒞}
    (X0 : O0 ≅ RelativeModel) (M : O1 ≅ O2) (D : O2 ≅ RelativeModel)
    (e01 : O0 = O1) (e02 : O0 = O2) (e12 : O1 = O2) (e32 : RelativeModel = O2)
    (c : X0 = eqToIso e01 ≪≫ M ≪≫ D) (k : X0 = eqToIso e02 ≪≫ D)
    (s : M = eqToIso e12 ≪≫ D ≪≫ eqToIso e32) : D = eqToIso e32.symm := by
  subst e01 e02 e32
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl] at c k s ⊢
  rw [s, k] at c
  have hc := congrArg Iso.hom c
  simp only [Iso.trans_hom] at hc
  ext
  simpa using (cancel_epi D.hom).1 (hc.symm.trans (Category.comp_id D.hom).symm)

private theorem dom_congr_a {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (a₁ a₂ : T ⟶ P) (h : a₁ = a₂) [IsProper a₁]
    [IsProper a₂] (ha₁ : LocallyProjective K a₁) (ha₂ : LocallyProjective K a₂)
    (u : X ⟶ T) [IsOpenImmersion u] (H₁ : IsPullback u (𝟙 X) a₁ j) (H₂ : IsPullback u (𝟙 X) a₂ j)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayDominatedNatIso j p a₁ ha₁ u H₁ E hE =
      eqToIso (by rw [h]) ≪≫ lerayDominatedNatIso j p a₂ ha₂ u H₂ E hE := by
  subst h
  simp

private theorem dom_congr_p {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
    (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j) (p₁ p₂ : P ⟶ S) (h : p₁ = p₂)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayDominatedNatIso j p₁ a ha u H E hE =
      eqToIso (by rw [h]) ≪≫ lerayDominatedNatIso j p₂ a ha u H E hE ≪≫ eqToIso (by rw [h]) := by
  subst h
  simp

end BC_L1r

open BC_L1r

/-- Model independence in the dominated case is the dominated comparison -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X P S T : Scheme.{0}} (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsProper p] (u : X ⟶ T) [IsOpenImmersion u] [QuasiCompact u] (a : T ⟶ P) [IsProper a]
    [LocallyOfFiniteType ((a ≫ p) ≫ w)] [LocallyOfFiniteType (p ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (ha : LocallyProjective K a) (hap : LocallyProjective K (a ≫ p)) (hp : LocallyProjective K p)
    (h : u ≫ a ≫ p = j ≫ p) (H : IsPullback u (𝟙 X) a j) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayIndependentNatIso w u (a ≫ p) j p hap hp h E hE = lerayDominatedNatIso j p a ha u H E hE := by
  have h1 : LocallyProjective K (𝟙 T) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K ((a ≫ p) ≫ w) (𝟙 T)
  have H0 : IsPullback u (𝟙 X) (𝟙 T) u := IsPullback.of_vert_isIso ⟨by simp⟩
  have H00 : IsPullback u (𝟙 X) (𝟙 T ≫ 𝟙 T) u := IsPullback.of_vert_isIso ⟨by simp⟩
  have h11 : LocallyProjective K (𝟙 T ≫ 𝟙 T) := by rw [Category.comp_id]; exact h1

  have c := lerayDominatedNatIso_cocycle u (a ≫ p) (𝟙 T) h1 u H0 (𝟙 T) h1 u H0 h11 H00 E hE
  have k := dom_congr_a u (a ≫ p) (𝟙 T ≫ 𝟙 T) (𝟙 T) (Category.comp_id _) h11 h1 u H00 H0 E hE
  have s := dom_congr_p u (𝟙 T) h1 u H0 (𝟙 T ≫ a ≫ p) (a ≫ p) (Category.id_comp _) E hE
  have hD := idem_abs _ _ _ _ _ _ _ c k s
  rw [lerayIndependentNatIso_eq_of_dominating w u (a ≫ p) j p hap hp h u (𝟙 T) a h1 ha
    (Category.id_comp _) H0 H ((a ≫ p) ≫ w) E hE, hD]
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

end WeilConjectures.Etale
end

end
