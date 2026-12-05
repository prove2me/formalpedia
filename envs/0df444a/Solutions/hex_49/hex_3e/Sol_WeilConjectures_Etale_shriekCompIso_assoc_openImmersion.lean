-- Prove2me | solution 1 for WeilConjectures.Etale.shriekCompIso_assoc_openImmersion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:56.370469+00:00
-- url     : https://prove2.me/submissions/707bf484-68fb-403c-99be-72ed8dd7644d

import Mathlib
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_c5.hex_b9.Thm_WeilConjectures_TraceFormula_Glue_conj_eq_of_unit
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekCompIso_assoc_openImmersion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Conj

variable {C D : Type*} [Category C] [Category D]

theorem conj_leftAdjointUniq_ofNatIsoRight {F F' : C ⥤ D} {G G' : D ⥤ C} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G') (e : G' ≅ G) :
    conjugateEquiv adj2 adj1 (adj1.leftAdjointUniq (adj2.ofNatIsoRight e)).hom = e.hom := by
  apply conj_eq_of_unit
  intro c
  rw [Adjunction.unit_leftAdjointUniq_hom_app, unit_ofNatIsoRight_app]

end Conj


end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

open WeilConjectures.TraceFormula.Glue (conj_leftAdjointUniq_ofNatIsoRight)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


section Basic

theorem conj_shriekCompIso_inv {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (k : X ⟶ Y)
    [IsOpenImmersion k] :
    conjugateEquiv (shriekAdj (j ≫ k)) ((shriekAdj j).comp (shriekAdj k)) (shriekCompIso j k).inv =
      (restrCompIso j k).hom := by
  have h : conjugateEquiv ((shriekAdj j).comp (shriekAdj k)) (shriekAdj (j ≫ k))
      (shriekCompIso j k).hom = (restrCompIso j k).inv := by
    unfold shriekCompIso
    exact (conj_leftAdjointUniq_ofNatIsoRight _ _ _).trans (Iso.symm_hom _)
  rw [← cancel_mono (restrCompIso j k).inv, Iso.hom_inv_id, ← h, conjugateEquiv_comp,
    Iso.hom_inv_id, conjugateEquiv_id]

end Basic

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (F' : Ub' ⟶ Ub')

end Setting

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (F' : Ub' ⟶ Ub')

end Setting2

section Geom

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

end Geom

section LambdaForget

section PhiLambda

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambda

section PhiLambdaCoh

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (F' : Ub' ⟶ Ub')

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

variable (iU' : Ub' ⟶ Xb)
  [IsOpenImmersion iU']

end PhiLambdaGen

section OpenSide

variable {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U U' : Scheme.{0}}
  (c : X ⟶ Spec (.of κ))
  (jX : U ⟶ X)
  [IsOpenImmersion jX]
  (j' : U' ⟶ U)
  [IsOpenImmersion j']

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh
end

end

section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.PullbackCoh (conj_shriekCompIso_inv)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- Associativity of the composition isomorphism of extension by zero along open immersions -/
theorem _root_.solution {W' W U P : Scheme.{0}} (b : W' ⟶ W) [IsOpenImmersion b] (ι : W ⟶ U)
    [IsOpenImmersion ι] (j : U ⟶ P) [IsOpenImmersion j] :
    Functor.whiskerRight (shriekCompIso b ι).inv (shriek j) ≫ (shriekCompIso (b ≫ ι) j).inv ≫
        eqToHom (by simp only [Category.assoc]) =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (shriek b) (shriekCompIso ι j).inv ≫
        (shriekCompIso b (ι ≫ j)).inv := by
  have hc : ∀ (φ ψ : W' ⟶ P) [IsOpenImmersion φ] [IsOpenImmersion ψ] (h : φ = ψ) (e : shriek φ = shriek ψ),
      conjugateEquiv (shriekAdj ψ) (shriekAdj φ) (eqToHom e) = eqToHom (by subst h; rfl) := by
    intro φ ψ _ _ h e
    subst h
    simp only [eqToHom_refl, conjugateEquiv_id]
  apply (conjugateEquiv (shriekAdj (b ≫ ι ≫ j)) (((shriekAdj b).comp (shriekAdj ι)).comp (shriekAdj j))).injective
  rw [← conjugateEquiv_comp _ ((shriekAdj (b ≫ ι)).comp (shriekAdj j)) _,
    ← conjugateEquiv_comp _ (shriekAdj ((b ≫ ι) ≫ j)) _,
    ← conjugateEquiv_comp _ ((shriekAdj b).comp ((shriekAdj ι).comp (shriekAdj j))) _,
    ← conjugateEquiv_comp _ ((shriekAdj b).comp (shriekAdj (ι ≫ j))) _,
    conjugateEquiv_whiskerRight, conjugateEquiv_whiskerLeft, conj_shriekCompIso_inv, conj_shriekCompIso_inv,
    conj_shriekCompIso_inv, conj_shriekCompIso_inv, conjugateEquiv_associator_hom,
    hc _ _ (Category.assoc b ι j)]
  ext F : 2
  apply Sheaf.hom_ext
  ext V : 2
  simp [restrCompIso, Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousComp,
    etaleMapCompIso]
  simp [restr, Functor.sheafPushforwardContinuousNatTrans]
  erw [Category.comp_id]
  rfl

end WeilConjectures.Etale
end

end
