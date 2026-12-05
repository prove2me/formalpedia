-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChart_square_field
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:42:26.183316+00:00
-- url     : https://prove2.me/submissions/f7eeb998-c9b6-4201-b116-7535b6bb2f48

import Mathlib
import Theorems.hex_fc.hex_e7.Thm_WeilConjectures_Etale_etaleChartAt_restrict_corner
import Theorems.hex_e0.hex_f3.Thm_WeilConjectures_Etale_etaleChart_square_iso
import Theorems.hex_be.hex_3a.Thm_WeilConjectures_Etale_etale_rationalPoints_cover
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_a2.hex_f1.Thm_WeilConjectures_Etale_higher_openCounit_jointly_epi
import Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec
import Theorems.hex_31.hex_8c.Thm_WeilConjectures_Etale_relativeChartAt_restrict_corner

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChart_square_field`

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

/-- The square (2.9.3) over the base field -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A' : Type} [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (ψ : K →ₐ[K] A') (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of K)) (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) = u)
    (hue : Etale u) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (u' : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of (MvPolynomial (Fin e) K)))
    (hψ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) ψ.toRingHom)) = u')
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u']
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) A')))]
    (m' : Model u') [IsFinite m'.p] (hm' : LocallyProjective K m'.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))))
    (hC : LocallyProjective K C.p)
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {vPC : C'.P ⟶ C.P} (hJC : IsPullback u' C'.j C.j vPC) (hPC : IsPullback vPC C'.p C.p u)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of K)}
    (hf : u' ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) = f)
    (hf' : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ K e u' m' hm' C hC hf c hc = etaleChartAt ℓ hℓ K A' e u m hm C' hC' hf' c hc := by
  classical

  have hψK : ψ = Algebra.ofId K A' := Subsingleton.elim _ _
  have huK : Spec.map (CommRingCat.ofHom (algebraMap K A')) = u := by rw [← hψ, hψK]; rfl
  have hueK : Etale (Spec.map (CommRingCat.ofHom (algebraMap K A'))) := huK ▸ hue
  obtain ⟨n, χ, hσo, -, hσ'o, hσ'cov⟩ := etale_rationalPoints_cover A' hueK e
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing K A'
  have : Etale u := hue
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K K))) ℓ hℓ
  have hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin e) K)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K K))) ℓ hℓ
  have hι : LocallyProjective K (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) :=
    locallyProjective_of_finite_spec K _ _
  have hsm0 : SmoothOfRelativeDimension 0 u := (Etale.iff_smoothOfRelativeDimension_zero (f := u)).mp hue
  have : SmoothOfRelativeDimension e
      (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))) := relativePolynomial_smooth A' e
  have hsm : SmoothOfRelativeDimension (e + 0) (c.j ≫ c.p) := by
    rw [c.fac, ← hf']; exact smoothOfRelativeDimension_comp e 0 _ _
  have hdc : ∀ s : Spec (.of K), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (e + 0 : ℕ) := fun s =>
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (c.j ≫ c.p) (e + 0) s

  have mk : ∀ {Y Ys Z Zs : Scheme.{0}} {vY : Ys ⟶ Y} {ws : Ys ⟶ Zs} {w : Y ⟶ Z} {t : Zs ⟶ Z}
      (_ : IsPullback vY ws w t) (a : Model w),
      ∃ (as : Model ws) (vP : as.P ⟶ a.P), IsPullback vY as.j a.j vP ∧ IsPullback vP as.p a.p t ∧
        (LocallyProjective K (pullback.snd a.p t) → LocallyProjective K as.p) := by
    intro Y Ys Z Zs vY ws w t hW a
    have hb : IsPullback (pullback.fst a.p t) (pullback.snd a.p t) a.p t := IsPullback.of_hasPullback _ _
    let js : Ys ⟶ pullback a.p t := pullback.lift (vY ≫ a.j) ws (by rw [Category.assoc, a.fac]; exact hW.w)
    have hJs : IsPullback vY js a.j (pullback.fst a.p t) :=
      IsPullback.of_bot (by rw [pullback.lift_snd, a.fac]; exact hW) (pullback.lift_fst _ _ _).symm hb
    have : IsOpenImmersion js :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) hJs inferInstance
    exact ⟨{ P := pullback a.p t, j := js, p := pullback.snd a.p t, fac := pullback.lift_snd _ _ _ },
      pullback.fst a.p t, hJs, hb, fun h => h⟩
  have lpsnd : ∀ {P Z Zs : Scheme.{0}} (p : P ⟶ Z) (t : Zs ⟶ Z) (w : Z ⟶ Spec (.of K))
      [LocallyOfFiniteType (t ≫ w)], LocallyProjective K p → LocallyProjective K (pullback.snd p t) := by
    intro P Z Zs p t w _ hp
    rw [← pullbackSymmetry_hom_comp_fst]
    exact WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed _
      (WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst t p w hp)
  have lft : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
      (g : R →ₐ[K] S), LocallyOfFiniteType (Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
    intro R S _ _ _ _ _ g
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : g.toRingHom.comp (algebraMap K R) = algebraMap K S := g.comp_algebraMap
    rw [this, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine NatTrans.ext (funext fun ν => ?_)
  refine higher_openCounit_jointly_epi ℓ (fun _ => Spec (.of (MvPolynomial (Fin e) K)))
    (fun k => Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom))) hσ'cov c.j c.p K hc
    e hdc hS ν _ _ (fun k => ?_)

  have := hσo k
  have := hσ'o k
  have sqχ : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)))
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))))
      (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))))
      (Spec.map (CommRingCat.ofHom (χ k).toRingHom)) := by
    have h := polynomialBaseChange_isPullback (.of A') (.of K) (CommRingCat.ofHom (χ k).toRingHom) e
    simpa only [CommRingCat.hom_ofHom, ← MvPolynomial.algebraMap_eq] using h
  obtain ⟨uσ, huσ⟩ : ∃ x, Spec.map (CommRingCat.ofHom (χ k).toRingHom) ≫ u = x := ⟨_, rfl⟩
  obtain ⟨u'σ, hu'σ⟩ : ∃ x,
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)) ≫ u' = x := ⟨_, rfl⟩
  have hψσ : Spec.map (CommRingCat.ofHom ((χ k).comp ψ).toRingHom) = uσ := by
    rw [← huσ, ← hψ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hψσ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) ((χ k).comp ψ).toRingHom)) = u'σ := by
    rw [← hu'σ, ← hψ', ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun p => (MvPolynomial.map_map _ _ p).symm
  have : Flat uσ := huσ ▸ inferInstance
  have : LocallyOfFinitePresentation uσ := huσ ▸ inferInstance
  have : LocallyQuasiFinite uσ := huσ ▸ inferInstance
  have hueσ : Etale uσ := huσ ▸ inferInstance
  have : Flat u'σ := hu'σ ▸ inferInstance
  have : LocallyOfFinitePresentation u'σ := hu'σ ▸ inferInstance
  have : LocallyQuasiFinite u'σ := hu'σ ▸ inferInstance
  obtain ⟨mσ, hmσ⟩ : ∃ x : Model uσ,
      x = ({ P := m.P, j := Spec.map (CommRingCat.ofHom (χ k).toRingHom) ≫ m.j, p := m.p,
             fac := by rw [Category.assoc, m.fac, huσ] } : Model uσ) := ⟨_, rfl⟩
  have : IsFinite mσ.p := by subst hmσ; exact inferInstanceAs (IsFinite m.p)
  have hmσ' : LocallyProjective K mσ.p := by subst hmσ; exact hm
  obtain ⟨m'σ, hm'σ⟩ : ∃ x : Model u'σ,
      x = ({ P := m'.P,
             j := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)) ≫ m'.j,
             p := m'.p, fac := by rw [Category.assoc, m'.fac, hu'σ] } : Model u'σ) := ⟨_, rfl⟩
  have : IsFinite m'σ.p := by subst hm'σ; exact inferInstanceAs (IsFinite m'.p)
  have hm'σ' : LocallyProjective K m'σ.p := by subst hm'σ; exact hm'
  obtain ⟨C'σ, vσ, hJσ, hPσ, hpσ⟩ := mk sqχ C'
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (χ k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A'))) := lft (χ k)
  have hC'σ : LocallyProjective K C'σ.p :=
    hpσ (lpsnd C'.p _ (Spec.map (CommRingCat.ofHom (algebraMap K A'))) hC')
  obtain ⟨fσ, hfσ⟩ : ∃ x,
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)) ≫ f = x := ⟨_, rfl⟩
  have hfσ' : Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) ≫ uσ = fσ := by
    rw [← huσ, ← hfσ, ← hf', ← Category.assoc, ← sqχ.w, Category.assoc]
  have hfσL : u'σ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) = fσ := by
    rw [← hu'σ, ← hfσ, ← hf, Category.assoc]
  obtain ⟨cσ, hcσ⟩ : ∃ x : Model fσ,
      x = ({ P := c.P,
             j := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)) ≫ c.j,
             p := c.p, fac := by rw [Category.assoc, c.fac, hfσ] } : Model fσ) := ⟨_, rfl⟩
  have hcσ' : LocallyProjective K cσ.p := by subst hcσ; exact hc
  have h₁ : cσ.j ≫ cσ.p = ((Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)) ≫
      𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) ≫ c.j) ≫ c.p := by
    subst hcσ; simp only [Category.comp_id, Category.assoc]
  have : ∀ x, ((lerayShriekAb (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)))
      (𝟙 (Spec (.of (MvPolynomial (Fin e) A'))))).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ _ _ x
  obtain ⟨E, hE⟩ : ∃ E : CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ higher cσ (2 * e) ≅
      CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙
        RfShriek.higher (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)))
          (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) 0 ⋙ RfShriek.higher c.j c.p (2 * e),
      E = (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K)))
      cσ.j cσ.p c.j c.p (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)))
      (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) hcσ' hc hι h₁ (e + 0) 0 ℓ hdc hS
      (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))))
      (constantLevelComplex_isLevel ℓ (Spec (.of (MvPolynomial (Fin e) K))))
      (fun x b => constantLevelShriek_isPrimary ℓ
        (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)))
        (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) x b)) := ⟨_, rfl⟩
  have h1 := relativeChartAt_restrict_corner ℓ hℓ K e
    (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom))) c hc cσ hcσ' hS hY hι hdc h₁
    ν E hE u' hf m' hm' C hC u'σ hu'σ hfσL m'σ hm'σ hm'σ'
  have h2 := etaleChartAt_restrict_corner ℓ hℓ K e (χ k) (Spec.map (CommRingCat.ofHom (χ k).toRingHom)) rfl
    (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom))) rfl u m hm C' hC' hf' c hc
    uσ huσ mσ hmσ hmσ' C'σ hC'σ hJσ hPσ hfσ hfσ' cσ hcσ hcσ' hS hι hdc h₁ ν E hE
  have hJ3 : IsPullback u'σ C'σ.j C.j (vσ ≫ vPC) := by rw [← hu'σ]; exact hJσ.paste_horiz hJC
  have hP3 : IsPullback (vσ ≫ vPC) C'σ.p C.p uσ := by rw [← huσ]; exact hPσ.paste_horiz hPC
  have h3 := etaleChart_square_iso ℓ hℓ ((χ k).comp ψ) e uσ hψσ hueσ u'σ hψσ' m'σ hm'σ' C hC mσ hmσ' C'σ hC'σ
    hJ3 hP3
    hfσL hfσ' cσ hcσ'
  exact (cancel_epi (E.hom.app ν)).1 (h1.trans ((NatTrans.congr_app h3 ν).trans h2.symm))

end WeilConjectures.Etale
end

end
