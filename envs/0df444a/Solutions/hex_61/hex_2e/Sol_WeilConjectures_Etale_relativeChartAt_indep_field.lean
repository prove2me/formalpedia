-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_indep_field
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:26:10.505693+00:00
-- url     : https://prove2.me/submissions/3a5d7e00-afb0-419b-b212-3ee0c09d5483

import Mathlib
import Theorems.hex_17.hex_c2.Thm_WeilConjectures_Etale_exists_affine_chart_restriction
import Theorems.hex_08.hex_88.Thm_WeilConjectures_Etale_exists_finset_closedPoints_cover
import Theorems.hex_a2.hex_f1.Thm_WeilConjectures_Etale_higher_openCounit_jointly_epi
import Theorems.hex_a4.hex_03.Thm_WeilConjectures_Etale_relativeChartAt_local_indep
import Theorems.hex_19.hex_ee.Thm_WeilConjectures_Etale_relativeChartAt_restrict_of_le

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_indep_field`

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

set_option backward.isDefEq.respectTransparency.types false in

/-- Over an algebraically closed field, the chart trace of a smooth scheme does not depend on the chart -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (n : ℕ) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (MvPolynomial (Fin (n + 1)) K)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {f : X ⟶ Spec (.of K)} [SmoothOfRelativeDimension (n + 1) f]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (n + 1)) K))) = f)
    (hv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (n + 1)) K))) = f)
    (au : Model u) [IsFinite au.p] (hau : LocallyProjective K au.p)
    (av : Model v) [IsFinite av.p] (hav : LocallyProjective K av.p)
    (C C' : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (n + 1)) K)))))
    (hC : LocallyProjective K C.p) (hC' : LocallyProjective K C'.p)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ K (n + 1) u au hau C hC hu c hc =
      relativeChartAt ℓ hℓ K (n + 1) v av hav C' hC' hv c hc := by
  classical
  have : Smooth f := SmoothOfRelativeDimension.smooth (n := n + 1) (f := f)
  have hLFT : LocallyOfFiniteType f := inferInstance
  have hdf (s : Spec (.of K)) : topologicalKrullDim ↥(f.base ⁻¹' {s}) ≤ (n + 1 : ℕ) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le f (n + 1) s

  have key : ∀ x : X, IsClosed ({x} : Set X) → ∃ (W : Scheme.{0}) (ιW : W ⟶ X) (_ : IsOpenImmersion ιW),
      x ∈ Set.range ιW ∧ ∀ ν : ℕ,
        (RfShriek.higher c.j c.p (2 * (n + 1))).map ((openCounitLevels ℓ ιW).app ν) ≫
            (relativeChartAt ℓ hℓ K (n + 1) u au hau C hC hu c hc).app ν =
          (RfShriek.higher c.j c.p (2 * (n + 1))).map ((openCounitLevels ℓ ιW).app ν) ≫
            (relativeChartAt ℓ hℓ K (n + 1) v av hav C' hC' hv c hc).app ν := by
    intro x hx
    obtain ⟨B, _, _, ιB, _, ⟨q, rfl⟩, hFT, hfB, hres⟩ := exists_affine_chart_restriction f (n + 1) x
    obtain ⟨g, hg, hgg⟩ := hres u hu
    obtain ⟨g', hg', hgg'⟩ := hres v hv
    have : SmoothOfRelativeDimension (n + 1) (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
      have h0 : SmoothOfRelativeDimension (0 + (n + 1)) (ιB ≫ f) := inferInstance
      rw [Nat.zero_add] at h0
      rw [← hfB]; exact h0
    have hq : IsClosed ({q} : Set (PrimeSpectrum B)) := by
      have e : ({q} : Set (Spec (.of B))) = ιB ⁻¹' {ιB q} := by
        ext y; simp [ιB.isOpenEmbedding.injective.eq_iff]
      have := hx.preimage ιB.continuous
      rw [← e] at this
      exact this
    obtain ⟨B', _, _, _, _, _, hB'o, ⟨q', hq'⟩, hB'FT, hEq⟩ := relativeChartAt_local_indep ℓ hℓ n g g' hgg hgg' q hq
    let ιW : Spec (.of B') ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap B B')) ≫ ιB
    have : IsOpenImmersion ιW := by have := hB'o; infer_instance
    refine ⟨Spec (.of B'), ιW, this, ⟨q', ?_⟩, fun ν => ?_⟩
    · change ιB ((Spec.map (CommRingCat.ofHom (algebraMap B B'))).base q') = ιB q
      rw [← hq']
      rfl
    have hfW : ιW ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K B')) := by
      simp only [ιW, Category.assoc, hfB, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [← IsScalarTower.algebraMap_eq K B B']
    obtain ⟨cW, hcW⟩ : ∃ cW : Model (Spec.map (CommRingCat.ofHom (algebraMap K B'))),
        cW = ({ P := c.P, j := ιW ≫ c.j, p := c.p, fac := by rw [Category.assoc, c.fac, hfW] } : Model _) :=
      ⟨_, rfl⟩
    have hcW' : LocallyProjective K cW.p := by subst hcW; exact hc
    obtain ⟨e, he⟩ := relativeChartAt_restrict_of_le ℓ hℓ K (n + 1) ιW c hc hdf hfW ν cW hcW hcW'
    have huW : ιW ≫ u =
        Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom) := by
      simp only [ιW, Category.assoc, hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    have hvW : ιW ≫ v =
        Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g').toRingHom) := by
      simp only [ιW, Category.assoc, hg', ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    have i1 : Flat (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom)) := by
      rw [← huW]; infer_instance
    have i2 : LocallyOfFinitePresentation
        (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom)) := by
      rw [← huW]; infer_instance
    have i3 : LocallyQuasiFinite
        (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom)) := by
      rw [← huW]; infer_instance
    have i4 : Flat (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g').toRingHom)) := by
      rw [← hvW]; infer_instance
    have i5 : LocallyOfFinitePresentation
        (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g').toRingHom)) := by
      rw [← hvW]; infer_instance
    have i6 : LocallyQuasiFinite
        (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g').toRingHom)) := by
      rw [← hvW]; infer_instance
    have hufW : Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (n + 1)) K))) =
          Spec.map (CommRingCat.ofHom (algebraMap K B')) := by
      rw [← huW, ← hfW, Category.assoc, hu]
    have hvfW : Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g').toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (n + 1)) K))) =
          Spec.map (CommRingCat.ofHom (algebraMap K B')) := by
      rw [← hvW, ← hfW, Category.assoc, hv]
    obtain ⟨aW, haW⟩ : ∃ aW : Model (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom)),
        aW = ({ P := au.P, j := ιW ≫ au.j, p := au.p, fac := by rw [Category.assoc, au.fac, huW] } : Model _) :=
      ⟨_, rfl⟩
    obtain ⟨avW, havW⟩ : ∃ avW : Model (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g').toRingHom)),
        avW = ({ P := av.P, j := ιW ≫ av.j, p := av.p, fac := by rw [Category.assoc, av.fac, hvW] } : Model _) :=
      ⟨_, rfl⟩
    have iaW : IsFinite aW.p := by subst haW; exact inferInstanceAs (IsFinite au.p)
    have iavW : IsFinite avW.p := by subst havW; exact inferInstanceAs (IsFinite av.p)
    have haW' : LocallyProjective K aW.p := by subst haW; exact hau
    have havW' : LocallyProjective K avW.p := by subst havW; exact hav
    have h1 := he u hu au hau C hC _ huW hufW aW haW haW'
    have h2 := he v hv av hav C' hC' _ hvW hvfW avW havW havW'
    have h3 := hEq i1 i2 i3 i4 i5 i6 aW iaW haW' avW iavW havW' C C' hC hC' cW hcW'

    have h3' : relativeChartAt ℓ hℓ K (n + 1) _ aW haW' C hC hufW cW hcW' =
        relativeChartAt ℓ hℓ K (n + 1) _ avW havW' C' hC' hvfW cW hcW' := h3
    refine (cancel_epi e.hom).1 (h1.trans (Eq.trans ?_ h2.symm))
    rw [h3']
  choose W ιW hιW hxW hW using key

  let O : X → Set X := fun x => if hx : IsClosed ({x} : Set X) then Set.range (ιW x hx) else ∅
  have hO : ∀ x, IsClosed ({x} : Set X) → IsOpen (O x) ∧ x ∈ O x := by
    intro x hx
    have := hιW x hx
    simp only [O, dif_pos hx]
    exact ⟨(ιW x hx).isOpenEmbedding.isOpen_range, hxW x hx⟩
  obtain ⟨s, hsC, hscov⟩ := exists_finset_closedPoints_cover f O hO
  let pt : Fin s.card → X := fun i => (s.equivFin.symm i : X)
  have hpt : ∀ i, IsClosed ({pt i} : Set X) := fun i => hsC _ (s.equivFin.symm i).2
  have : ∀ i, IsOpenImmersion (ιW (pt i) (hpt i)) := fun i => hιW _ _
  have hcov : ∀ y : X, ∃ i, y ∈ Set.range (ιW (pt i) (hpt i)) := by
    intro y
    obtain ⟨x, hxs, hy⟩ := hscov y
    refine ⟨s.equivFin ⟨x, hxs⟩, ?_⟩
    have hpx : pt (s.equivFin ⟨x, hxs⟩) = x := by simp [pt]
    have hy' : y ∈ O x := hy
    simp only [O, dif_pos (hsC x hxs)] at hy'
    have hr : ∀ (x' : X) (hx' : IsClosed ({x'} : Set X)), x' = x →
        Set.range (ιW x' hx') = Set.range (ιW x (hsC x hxs)) := by
      rintro x' hx' rfl; rfl
    rw [hr _ _ hpx]
    exact hy'
  have hd : ∀ s : Spec (.of K), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (n + 1 : ℕ) := by
    intro s
    rw [c.fac]
    exact hdf s
  have hℓS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := isUnit_natCast (𝟙 (Spec (.of K))) ℓ hℓ
  refine NatTrans.ext (funext fun ν => ?_)
  exact higher_openCounit_jointly_epi ℓ (fun i => W (pt i) (hpt i)) (fun i => ιW (pt i) (hpt i)) hcov c.j c.p K hc
    (n + 1) hd hℓS ν _ _ (fun i => hW (pt i) (hpt i) ν)

end WeilConjectures.Etale
end

end
