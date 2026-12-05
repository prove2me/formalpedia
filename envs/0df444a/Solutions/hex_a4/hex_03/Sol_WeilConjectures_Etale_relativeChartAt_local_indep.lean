-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_local_indep
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T00:07:52.507741+00:00
-- url     : https://prove2.me/submissions/60f6a39b-9d8c-48f1-b392-e4cc9fd2b6e4

import Mathlib
import Theorems.hex_41.hex_c6.Thm_WeilConjectures_Etale_chart_chain_lemma
import Theorems.hex_68.hex_6c.Thm_WeilConjectures_Etale_exists_away_finiteModel
import Theorems.hex_87.hex_f2.Thm_WeilConjectures_Etale_relativeChartAt_oneCoord

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_local_indep`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private def TraceEq (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) (n : ℕ)
    {B : Type} [CommRing B] [Algebra K B] [TopologicalSpace.NoetherianSpace (Spec (.of B))]
    (h₁ h₂ : MvPolynomial (Fin (n + 1)) K →ₐ[K] B) : Prop :=
  ∀ (_ : Flat (Spec.map (CommRingCat.ofHom (h₁).toRingHom))) (_ : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (h₁).toRingHom)))
        (_ : LocallyQuasiFinite (Spec.map (CommRingCat.ofHom (h₁).toRingHom))) (_ : Flat (Spec.map (CommRingCat.ofHom (h₂).toRingHom)))
        (_ : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (h₂).toRingHom))) (_ : LocallyQuasiFinite (Spec.map (CommRingCat.ofHom (h₂).toRingHom)))
        (a₁ : Model (Spec.map (CommRingCat.ofHom (h₁).toRingHom))) (_ : IsFinite a₁.p) (ha₁ : LocallyProjective K a₁.p)
        (a₂ : Model (Spec.map (CommRingCat.ofHom (h₂).toRingHom))) (_ : IsFinite a₂.p) (ha₂ : LocallyProjective K a₂.p)
        (C₁ C₂ : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (n + 1)) K))))) (hC₁ : LocallyProjective K C₁.p) (hC₂ : LocallyProjective K C₂.p)
        (c : Model (Spec.map (CommRingCat.ofHom (algebraMap K B)))) (hc : LocallyProjective K c.p),
        relativeChartAt ℓ hℓ K (n + 1) (Spec.map (CommRingCat.ofHom (h₁).toRingHom)) a₁ ha₁ C₁ hC₁
            (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact (h₁).comp_algebraMap) c hc =
          relativeChartAt ℓ hℓ K (n + 1) (Spec.map (CommRingCat.ofHom (h₂).toRingHom)) a₂ ha₂ C₂ hC₂
            (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact (h₂).comp_algebraMap) c hc

set_option backward.isDefEq.respectTransparency.types false in

private theorem traceEq_of_step (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (n : ℕ) {B : Type} [CommRing B] [Algebra K B] [TopologicalSpace.NoetherianSpace (Spec (.of B))]
    {h₁ h₂ : MvPolynomial (Fin (n + 1)) K →ₐ[K] B} (hs : ∃ i : Fin (n + 1), ∀ j, j ≠ i →
      h₁ (MvPolynomial.X j) = h₂ (MvPolynomial.X j)) : TraceEq ℓ hℓ n h₁ h₂ := by
  obtain ⟨i, hi⟩ := hs
  intro _ _ _ _ _ _ a₁ _ ha₁ a₂ _ ha₂ C₁ C₂ hC₁ hC₂ c hc
  have hr : h₁.comp (MvPolynomial.rename (R := K) (Fin.succAbove i)) =
      h₂.comp (MvPolynomial.rename (R := K) (Fin.succAbove i)) := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact hi _ (Fin.succAbove_ne i j)
  have huv : Spec.map (CommRingCat.ofHom (h₁).toRingHom) ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := K) (Fin.succAbove i)).toRingHom) =
      Spec.map (CommRingCat.ofHom (h₂).toRingHom) ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := K) (Fin.succAbove i)).toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun φ : MvPolynomial (Fin n) K →ₐ[K] B => Spec.map (CommRingCat.ofHom φ.toRingHom)) hr
  exact relativeChartAt_oneCoord ℓ hℓ K n _ _ i huv a₁ ha₁ a₂ ha₂ C₁ C₂ hC₁ hC₂ _ _ c hc

private theorem chartGood_map' {K : Type} [Field K] {B B' : Type} [CommRing B] [CommRing B'] [Algebra K B]
    [Algebra K B'] {d : ℕ} (φ : B →ₐ[K] B') [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom))]
    {h : MvPolynomial (Fin d) K →ₐ[K] B} (hh : ChartGood h) : ChartGood (φ.comp h) := by
  obtain ⟨h1, h2, h3⟩ := hh
  have e : Spec.map (CommRingCat.ofHom (φ.comp h).toRingHom) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom h.toRingHom) := by
    rw [← Spec.map_comp]; rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> infer_instance

set_option backward.isDefEq.respectTransparency.types false in

/-- Local independence of the chart trace from the chart, smooth algebraic case -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (n : ℕ)
    [SmoothOfRelativeDimension (n + 1) (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f g : MvPolynomial (Fin (n + 1)) K →ₐ[K] B) (hf : ChartGood f) (hg : ChartGood g)
    (q : PrimeSpectrum B) (hq : IsClosed ({q} : Set (PrimeSpectrum B))) :
    ∃ (B' : Type) (_ : CommRing B') (_ : Algebra K B') (_ : Algebra B B') (_ : IsScalarTower K B B')
      (_ : IsNoetherianRing B'),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B'))) ∧
      (∃ q' : PrimeSpectrum B', q'.comap (algebraMap B B') = q) ∧ Algebra.FiniteType K B' ∧
      ∀ (_ : Flat (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp f).toRingHom))) (_ : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp f).toRingHom)))
        (_ : LocallyQuasiFinite (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp f).toRingHom))) (_ : Flat (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom)))
        (_ : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom))) (_ : LocallyQuasiFinite (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom)))
        (a₁ : Model (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp f).toRingHom))) (_ : IsFinite a₁.p) (ha₁ : LocallyProjective K a₁.p)
        (a₂ : Model (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom))) (_ : IsFinite a₂.p) (ha₂ : LocallyProjective K a₂.p)
        (C₁ C₂ : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (n + 1)) K))))) (hC₁ : LocallyProjective K C₁.p) (hC₂ : LocallyProjective K C₂.p)
        (c : Model (Spec.map (CommRingCat.ofHom (algebraMap K B')))) (hc : LocallyProjective K c.p),
        relativeChartAt ℓ hℓ K (n + 1) (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp f).toRingHom)) a₁ ha₁ C₁ hC₁
            (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact ((IsScalarTower.toAlgHom K B B').comp f).comp_algebraMap) c hc =
          relativeChartAt ℓ hℓ K (n + 1) (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom)) a₂ ha₂ C₂ hC₂
            (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact ((IsScalarTower.toAlgHom K B B').comp g).comp_algebraMap) c hc := by
  classical
  obtain ⟨B₁, _, _, _, _, hoB₁, ⟨q₁, hq₁⟩, hft₁, hchain⟩ := chart_chain_lemma K (n + 1) f g hf hg q hq
  have : IsNoetherianRing B₁ := Algebra.FiniteType.isNoetherianRing K B₁
  let f₁ := (IsScalarTower.toAlgHom K B B₁).comp f
  let g₁ := (IsScalarTower.toAlgHom K B B₁).comp g
  obtain ⟨l, hch, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hchain
  let Lc : List (MvPolynomial (Fin (n + 1)) K →ₐ[K] B₁) := f₁ :: l
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom K B B₁).toRingHom)) := hoB₁
  have hf₁ : ChartGood f₁ := chartGood_map' (IsScalarTower.toAlgHom K B B₁) hf
  have hgoodm : ∀ h ∈ Lc, ChartGood h :=
    List.IsChain.induction ChartGood Lc hch (fun x y hxy _ => hxy.2.1) (fun _ => hf₁)
  have hg₁ : g₁ ∈ Lc := by
    have h := List.getLast_mem (List.cons_ne_nil f₁ l)
    rw [hlast] at h; exact h

  let S := Lc.toFinset
  have hm : ∀ h : S, ∃ s : B₁, s ∉ q₁.asIdeal ∧ ∃ a : Model (Spec.map (CommRingCat.ofHom
      ((IsScalarTower.toAlgHom K B₁ (Localization.Away s)).comp h.1).toRingHom)),
      IsFinite a.p ∧ LocallyProjective K a.p :=
    fun h => exists_away_finiteModel K h.1 (hgoodm h.1 (List.mem_toFinset.mp h.2)) q₁
  choose s hs a hfa hpa using hm
  let t : B₁ := ∏ h, s h
  have ht : t ∉ q₁.asIdeal := by
    have : t ∈ q₁.asIdeal.primeCompl := prod_mem fun h _ => hs h
    exact this
  let B' := Localization.Away t
  let ψ₁ : B₁ →ₐ[K] B' := IsScalarTower.toAlgHom K B₁ B'
  have hoψ₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ₁.toRingHom)) := IsOpenImmersion.of_isLocalization t
  have : IsNoetherianRing B' := inferInstance

  have hmodel : ∀ h : S, ∃ a' : Model (Spec.map (CommRingCat.ofHom (ψ₁.comp h.1).toRingHom)),
      IsFinite a'.p ∧ LocallyProjective K a'.p := by
    intro h
    have hut : IsUnit (algebraMap B₁ B' (s h)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ h)))
        (IsLocalization.Away.algebraMap_isUnit t)
    let ρ : Localization.Away (s h) →+* B' := IsLocalization.Away.lift (s h) hut
    have hcomp : ρ.comp (algebraMap B₁ (Localization.Away (s h))) = algebraMap B₁ B' :=
      IsLocalization.Away.lift_comp (s h) hut
    have e1 : Spec.map (CommRingCat.ofHom (algebraMap B₁ B')) = Spec.map (CommRingCat.ofHom ρ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap B₁ (Localization.Away (s h)))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp]
    have e : Spec.map (CommRingCat.ofHom (ψ₁.comp h.1).toRingHom) = Spec.map (CommRingCat.ofHom ρ) ≫
        Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B₁ (Localization.Away (s h))).comp h.1).toRingHom) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun x => (congrArg (fun φ => φ (h.1 x)) hcomp).symm
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom ρ)) := by
      have : IsOpenImmersion (Spec.map (CommRingCat.ofHom ρ) ≫
          Spec.map (CommRingCat.ofHom (algebraMap B₁ (Localization.Away (s h))))) := by
        rw [← e1]; exact IsOpenImmersion.of_isLocalization t
      have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ (Localization.Away (s h))))) :=
        IsOpenImmersion.of_isLocalization (s h)
      exact IsOpenImmersion.of_comp _ (Spec.map (CommRingCat.ofHom (algebraMap B₁ (Localization.Away (s h)))))
    have := hfa h
    have hfac : (Spec.map (CommRingCat.ofHom ρ) ≫ (a h).j) ≫ (a h).p =
        Spec.map (CommRingCat.ofHom (ψ₁.comp h.1).toRingHom) := by
      rw [Category.assoc, (a h).fac, e]
    exact ⟨⟨(a h).P, Spec.map (CommRingCat.ofHom ρ) ≫ (a h).j, (a h).p, hfac⟩, hfa h, hpa h⟩

  have hD := relativePolynomialModel_locallyProjective K K (n + 1)
  have hch' : List.IsChain (fun x y => x ∈ Lc ∧ y ∈ Lc ∧ ChartStep x y) Lc := List.IsChain.iff_mem.mp hch
  have hprop : ∀ h ∈ Lc, TraceEq ℓ hℓ n (ψ₁.comp f₁) (ψ₁.comp h) := by
    refine List.IsChain.induction (fun h => TraceEq ℓ hℓ n (ψ₁.comp f₁) (ψ₁.comp h)) Lc hch' ?_ ?_
    · rintro x y ⟨hx, -, hst⟩ hPx
      obtain ⟨a'x, fx, px⟩ := hmodel ⟨x, List.mem_toFinset.mpr hx⟩
      have hgx := chartGood_map' ψ₁ (hgoodm x hx)
      intro i1 i2 i3 i4 i5 i6 a₁ fa₁ ha₁ a₂ fa₂ ha₂ C₁ C₂ hC₁ hC₂ c hc
      have e1 := hPx i1 i2 i3 hgx.1 hgx.2.2 hgx.2.1 a₁ fa₁ ha₁ a'x fx px C₁ C₁ hC₁ hC₁ c hc
      have hst' : ∃ i : Fin (n + 1), ∀ j, j ≠ i →
          (ψ₁.comp x) (MvPolynomial.X j) = (ψ₁.comp y) (MvPolynomial.X j) := by
        obtain ⟨-, -, i, hi⟩ := hst
        exact ⟨i, fun j hj => by simp only [AlgHom.comp_apply, hi j hj]⟩
      have e2 := traceEq_of_step ℓ hℓ n hst' hgx.1 hgx.2.2 hgx.2.1 i4 i5 i6 a'x fx px a₂ fa₂ ha₂ C₁ C₂ hC₁ hC₂ c hc
      exact e1.trans e2
    · intro _
      exact traceEq_of_step ℓ hℓ n ⟨0, fun _ _ => rfl⟩
  have hPg := hprop g₁ hg₁
  have hF : ψ₁.comp f₁ = (IsScalarTower.toAlgHom K B B').comp f := by
    apply MvPolynomial.algHom_ext; intro i
    exact (IsScalarTower.algebraMap_apply B B₁ B' (f (MvPolynomial.X i))).symm
  have hG : ψ₁.comp g₁ = (IsScalarTower.toAlgHom K B B').comp g := by
    apply MvPolynomial.algHom_ext; intro i
    exact (IsScalarTower.algebraMap_apply B B₁ B' (g (MvPolynomial.X i))).symm
  rw [hF, hG] at hPg

  have eB : Spec.map (CommRingCat.ofHom (algebraMap B B')) =
      Spec.map (CommRingCat.ofHom (algebraMap B₁ B')) ≫ Spec.map (CommRingCat.ofHom (algebraMap B B₁)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B'))) := hoψ₁
  have hoB : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B'))) := by rw [eB]; infer_instance
  have hdisj : Disjoint ((Submonoid.powers t : Submonoid B₁) : Set B₁) q₁.asIdeal := by
    rw [Set.disjoint_left]
    rintro x ⟨k, rfl⟩ hx
    exact ht (q₁.isPrime.mem_of_pow_mem k hx)
  have hq''p := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) B' q₁.asIdeal q₁.isPrime hdisj
  let q'' : PrimeSpectrum B' := ⟨Ideal.map (algebraMap B₁ B') q₁.asIdeal, hq''p⟩
  have hq'' : q''.comap (algebraMap B B') = q := by
    ext1
    change Ideal.comap (algebraMap B B') (Ideal.map (algebraMap B₁ B') q₁.asIdeal) = q.asIdeal
    rw [IsScalarTower.algebraMap_eq B B₁ B', ← Ideal.comap_comap,
      show Ideal.comap (algebraMap B₁ B') (Ideal.map (algebraMap B₁ B') q₁.asIdeal) = q₁.asIdeal from
        IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers t) B' q₁.isPrime hdisj]
    exact congrArg PrimeSpectrum.asIdeal hq₁
  have : Algebra.FiniteType B₁ B' := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers t) B'
  have hft : Algebra.FiniteType K B' := Algebra.FiniteType.trans (S := B₁) inferInstance inferInstance
  exact ⟨B', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hoB, ⟨q'', hq''⟩, hft, hPg⟩

end WeilConjectures.Etale
end

end
