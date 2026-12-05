-- Prove2me | solution 1 for WeilConjectures.Etale.chartComposite_baseChange_of_top
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:06:05.630721+00:00
-- url     : https://prove2.me/submissions/a9f26f00-03b2-4dab-922e-324df954d8a9

import Mathlib
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app
import Theorems.hex_94.hex_37.Thm_WeilConjectures_Etale_higherShriekBaseChange_naturality
import Theorems.hex_b3.hex_6d.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_baseChange
import Theorems.hex_ff.hex_2e.Thm_WeilConjectures_Etale_qfTraceConstLevels_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartComposite_baseChange_of_top`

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

private theorem g_abstract {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    (V : 𝒞 ⥤ 𝒟) (R' : ℰ ⥤ 𝒟) {c0 c1 c2 c3 : 𝒞} {d0 d3 : 𝒟} {e0 e1 e2 e3 : ℰ}
    {E : c0 ⟶ c1} {Rτ : c1 ⟶ c2} {T : c2 ⟶ c3} {cS : V.obj c3 ⟶ d3}
    {a1 : V.obj c1 ⟶ R'.obj e0} {a2 : V.obj c2 ⟶ R'.obj e1}
    {La : e0 ⟶ e2} {vτ : e0 ⟶ e1} {cY : e1 ⟶ e3} {τ' : e2 ⟶ e3}
    {Lc : V.obj c0 ⟶ d0} {E' : d0 ⟶ R'.obj e2} {T' : R'.obj e3 ⟶ d3}
    (hE5 : V.map E ≫ a1 ≫ R'.map La = Lc ≫ E') (hNat : V.map Rτ ≫ a2 = a1 ≫ R'.map vτ)
    (hT : vτ ≫ cY = La ≫ τ') (hB7 : V.map T ≫ cS = (a2 ≫ R'.map cY) ≫ T') :
    V.map (E ≫ Rτ ≫ T) ≫ cS = Lc ≫ E' ≫ R'.map τ' ≫ T' := by
  have h2 : R'.map vτ ≫ R'.map cY = R'.map La ≫ R'.map τ' := by
    rw [← R'.map_comp, hT, R'.map_comp]
  rw [V.map_comp, V.map_comp]
  simp only [Category.assoc]
  rw [hB7]
  simp only [Category.assoc]
  rw [reassoc_of% hNat, reassoc_of% h2, reassoc_of% hE5]

private theorem g_read {𝒥 𝒞 𝒟 ℬ : Type*} [Category* 𝒥] [Category* 𝒞] [Category* 𝒟] [Category* ℬ]
    {F₁ : 𝒥 ⥤ 𝒟} (A : 𝒥 ⥤ ℬ) (B : ℬ ⥤ 𝒞) (G : 𝒞 ⥤ 𝒟) {F₃ : 𝒥 ⥤ 𝒞} {T : 𝒥 ⥤ 𝒟}
    (E : F₁ ≅ A ⋙ B ⋙ G) (σ' : A ⋙ B ⟶ F₃) (Top : F₃ ⋙ G ≅ T) (ν : 𝒥) :
    (E.hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight σ' G ≫ Top.hom).app ν =
      E.hom.app ν ≫ G.map (σ'.app ν) ≫ Top.hom.app ν := by
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app, Category.id_comp]

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 2) of the chart composite over an arbitrary base, given (Var 2) of the top trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [PerfectField K]
    {X Y S P Q X' Y' S' P' Q' : Scheme.{0}} (w : S ⟶ Spec (.of K)) (w' : S' ⟶ Spec (.of K))
    {u : X ⟶ Y} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    (ha : LocallyProjective K a.p)
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (hp : LocallyProjective K p)
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q] (hq : LocallyProjective K q)
    {u' : X' ⟶ Y'} [Flat u'] [LocallyOfFinitePresentation u'] (a' : Model u') [IsFinite a'.p]
    (ha' : LocallyProjective K a'.p)
    (j' : X' ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ S') [IsProper p'] (hp' : LocallyProjective K p')
    (k' : Y' ⟶ Q') [IsOpenImmersion k'] (q' : Q' ⟶ S') [IsProper q'] (hq' : LocallyProjective K q')
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    [IsLocallyNoetherian S] [IsLocallyNoetherian S'] [IsLocallyNoetherian Y] [IsLocallyNoetherian Y']
    (hfac : j ≫ p = ((a.j ≫ a.p) ≫ k) ≫ q) (hfac' : j' ≫ p' = ((a'.j ≫ a'.p) ≫ k') ≫ q') (d : ℕ)
    (hdim : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hdim' : ∀ s : S', topologicalKrullDim ↥((k' ≫ q').base ⁻¹' {s}) ≤ d)
    (hdim₀ : ∀ y : Y, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ 0)
    (hdim₀' : ∀ y : Y', topologicalKrullDim ↥((a'.j ≫ a'.p).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hY' : IsUnit (ℓ : Γ(Y', ⊤)))
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hS' : IsUnit (ℓ : Γ(S', ⊤)))
    {vX : X' ⟶ X} {vY : Y' ⟶ Y} {vS : S' ⟶ S} {vPa : a'.P ⟶ a.P} {vQ : Q' ⟶ Q} {vP : P' ⟶ P}
    (hJa : IsPullback vX a'.j a.j vPa) (hPa : IsPullback vPa a'.p a.p vY)
    (hK : IsPullback vY k' k vQ) (hQ : IsPullback vQ q' q vS)
    (hJ : IsPullback vX j' j vP) (hP : IsPullback vP p' p vS)
    (Top : CurveTr.Dsh ℓ Y ⋙ RfShriek.higher k q (2 * d) ≅ CurveTr.Dsh ℓ S)
    (Top' : CurveTr.Dsh ℓ Y' ⋙ RfShriek.higher k' q' (2 * d) ≅ CurveTr.Dsh ℓ S') (ν : ℕ)
    (hTop : (smallEtalePullback vS).map (Top.hom.app ν) ≫ (constIso vS ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ k q k' q' hK hQ (2 * d)).app ν ≫ Top'.hom.app ν) :
    (smallEtalePullback vS).map
        (((lerayNativeLevelsNatIso w j p k q a.j a.p hp hq ha hfac d 0 ℓ hdim hdim₀ hY hS :
            CurveTr.Dsh ℓ X ⋙ RfShriek.higher j p (2 * d) ≅
              CurveTr.Dsh ℓ X ⋙ higher a 0 ⋙ RfShriek.higher k q (2 * d)).hom ≫
          (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a)) (RfShriek.higher k q (2 * d)) ≫
          Top.hom).app ν) ≫
        (constIso vS ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP (2 * d)).app ν ≫
        ((lerayNativeLevelsNatIso w' j' p' k' q' a'.j a'.p hp' hq' ha' hfac' d 0 ℓ hdim' hdim₀' hY' hS' :
            CurveTr.Dsh ℓ X' ⋙ RfShriek.higher j' p' (2 * d) ≅
              CurveTr.Dsh ℓ X' ⋙ higher a' 0 ⋙ RfShriek.higher k' q' (2 * d)).hom ≫
          (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a')) (RfShriek.higher k' q' (2 * d)) ≫
          Top'.hom).app ν := by
  have hE5 := lerayNativeLevelsNatIso_baseChange w w' hp hq ha hfac hp' hq' ha' hfac' hJ hP hK hQ hJa hPa d 0 ℓ
    hdim hdim' hdim₀ hdim₀' hY hY' hS hS' _ rfl _ rfl ν
  have hNat := higherShriekBaseChange_naturality k q k' q' hK hQ (2 * d)
    (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) :
      CurveTr.Dsh ℓ X ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ Y).app ν)
  have hT := qfTraceConstLevels_baseChange ℓ a a' hJa hPa ν
  have hB7 := hTop
  rw [higherShriekBaseChangeLevels_app] at hB7
  rw [g_read, g_read]
  exact g_abstract (smallEtalePullback vS) (RfShriek.higher k' q' (2 * d)) hE5 hNat hT hB7

end WeilConjectures.Etale
end

end
