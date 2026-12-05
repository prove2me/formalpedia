-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:35.799483+00:00
-- url     : https://prove2.me/submissions/8c108334-a55d-401b-805b-a0d719d04067

import Mathlib
import Definitions.hex_6b.hex_98.Def_WeilConjectures_Etale_ChartLineAtHeavy
import Theorems.hex_a0.hex_a4.Thm_WeilConjectures_Etale_affineLineTop_baseChange
import Theorems.hex_71.hex_04.Thm_WeilConjectures_Etale_chartComposite_baseChange_of_top

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_baseChange`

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

/-- (Var 2) of the line chart trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {B B' : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing B'] [Algebra K B'] [Algebra.FiniteType K B'] (φ : B →ₐ[K] B')
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (Polynomial B)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u] [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    {x : X ⟶ Spec (.of B)} (hx : u ≫ (P1.ιU B ≫ P1.π B) = x)
    (c : Model x) (hc : LocallyProjective K c.p)
    {X' : Scheme.{0}} (u' : X' ⟶ Spec (.of (Polynomial B')))
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u'] [TopologicalSpace.NoetherianSpace X']
    (a' : Model u') [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    {x' : X' ⟶ Spec (.of B')} (hx' : u' ≫ (P1.ιU B' ≫ P1.π B') = x')
    (c' : Model x') (hc' : LocallyProjective K c'.p)
    {vX : X' ⟶ X} {vY : Spec (.of (Polynomial B')) ⟶ Spec (.of (Polynomial B))} {vPa : a'.P ⟶ a.P}
    {g' : P1 B' ⟶ P1 B} {vPc : c'.P ⟶ c.P}
    (hJa : IsPullback vX a'.j a.j vPa) (hPa : IsPullback vPa a'.p a.p vY)
    (hJ : IsPullback vY (P1.ιU B') (P1.ιU B) g') (hP : IsPullback g' (P1.π B') (P1.π B) (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (hJc : IsPullback vX c'.j c.j vPc) (hPc : IsPullback vPc c'.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom))) (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map ((chartLineAt ℓ hℓ B u a ha hx c hc).app ν) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc (2 * 1)).app ν ≫
        (chartLineAt ℓ hℓ B' u' a' ha' hx' c' hc').app ν := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : IsLocallyNoetherian (Spec (.of (Polynomial B))) := inferInstanceAs (IsLocallyNoetherian (Spec (.of (Polynomial B))))
  have : IsLocallyNoetherian (Spec (.of B)) := inferInstanceAs (IsLocallyNoetherian (Spec (.of B)))
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hr : LocallyProjective K (P1.π B) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K B (Iso.refl (Spec (.of B)))
  have : SmoothOfRelativeDimension 1 (P1.ιU B ≫ P1.π B) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU B ≫ P1.π B))
  have hfin : LocallyQuasiFinite (a.j ≫ a.p) := a.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
  have hdim₀ (y : Spec (.of (Polynomial B))) : topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (a.j ≫ a.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a.j ≫ a.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim (s : Spec (.of B)) : topologicalKrullDim ↥((P1.ιU B ≫ P1.π B).base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le _ 1 s
  have hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ P1.ιU B) ≫ P1.π B := by
    rw [c.fac, ← hx, a.fac, Category.assoc]
  have hY : IsUnit (ℓ : Γ(Spec (.of (Polynomial B)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap B (Polynomial B))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K B))) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of B), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K B))) ℓ hℓ
  have hL : chartLineAt ℓ hℓ B u a ha hx c hc =
      ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K B))) c.j c.p (P1.ιU B) (P1.π B)
          a.j a.p hc hr ha hfac 1 0 ℓ hdim hdim₀ hY hS :
          CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * 1) ≅
            CurveTr.Dsh ℓ X ⋙ higher a 0 ⋙ RfShriek.higher (P1.ιU B) (P1.π B) (2 * 1)).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a)) (RfShriek.higher (P1.ιU B) (P1.π B) (2 * 1)) ≫
        (affineLineTop ℓ hℓ B).hom) := rfl
  have : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing K B'
  have : IsLocallyNoetherian (Spec (.of (Polynomial B'))) := inferInstanceAs (IsLocallyNoetherian (Spec (.of (Polynomial B'))))
  have : IsLocallyNoetherian (Spec (.of B')) := inferInstanceAs (IsLocallyNoetherian (Spec (.of B')))
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B'))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hr' : LocallyProjective K (P1.π B') := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K B' (Iso.refl (Spec (.of B')))
  have : SmoothOfRelativeDimension 1 (P1.ιU B' ≫ P1.π B') := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU B' ≫ P1.π B'))
  have hfin' : LocallyQuasiFinite (a'.j ≫ a'.p) := a'.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u')
  have hdim₀' (y : Spec (.of (Polynomial B'))) : topologicalKrullDim ↥((a'.j ≫ a'.p).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (a'.j ≫ a'.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a'.j ≫ a'.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim' (s : Spec (.of B')) : topologicalKrullDim ↥((P1.ιU B' ≫ P1.π B').base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le _ 1 s
  have hfac' : c'.j ≫ c'.p = ((a'.j ≫ a'.p) ≫ P1.ιU B') ≫ P1.π B' := by
    rw [c'.fac, ← hx', a'.fac, Category.assoc]
  have hY' : IsUnit (ℓ : Γ(Spec (.of (Polynomial B')), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap B' (Polynomial B'))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K B'))) ℓ hℓ
  have hS' : IsUnit (ℓ : Γ(Spec (.of B'), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K B'))) ℓ hℓ
  have hL' : chartLineAt ℓ hℓ B' u' a' ha' hx' c' hc' =
      ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K B'))) c'.j c'.p (P1.ιU B') (P1.π B')
          a'.j a'.p hc' hr' ha' hfac' 1 0 ℓ hdim' hdim₀' hY' hS' :
          CurveTr.Dsh ℓ X' ⋙ RfShriek.higher c'.j c'.p (2 * 1) ≅
            CurveTr.Dsh ℓ X' ⋙ higher a' 0 ⋙ RfShriek.higher (P1.ιU B') (P1.π B') (2 * 1)).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a')) (RfShriek.higher (P1.ιU B') (P1.π B') (2 * 1)) ≫
        (affineLineTop ℓ hℓ B').hom) := rfl
  rw [hL, hL']
  exact chartComposite_baseChange_of_top ℓ (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (Spec.map (CommRingCat.ofHom (algebraMap K B'))) a ha c.j c.p hc (P1.ιU B) (P1.π B) hr a' ha' c'.j c'.p hc'
    (P1.ιU B') (P1.π B') hr' hfac hfac' 1 hdim hdim' hdim₀ hdim₀' hY hY' hS hS' hJa hPa hJ hP hJc hPc
    (affineLineTop ℓ hℓ B) (affineLineTop ℓ hℓ B') ν (affineLineTop_baseChange ℓ hℓ φ hJ hP ν)

end WeilConjectures.Etale
end

end
