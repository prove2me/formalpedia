-- Prove2me | solution 1 for WeilConjectures.Etale.exists_chart_cover_finite_flat_models
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:46.055801+00:00
-- url     : https://prove2.me/submissions/bab7b1eb-bcea-4581-90f5-1530443fddce

import Mathlib
import Theorems.hex_b8.hex_a6.Thm_AlgebraicGeometry_etale_open_composite_geometry
import Theorems.hex_e3.hex_a0.Thm_WeilConjectures_Etale_chartDatum_cover
import Theorems.hex_9d.hex_8d.Thm_WeilConjectures_Etale_chartDatum_restrict_nonempty
import Theorems.hex_9a.hex_08.Thm_WeilConjectures_Etale_exists_finite_locallyProjective_model

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_chart_cover_finite_flat_models`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- A cover by charts with finite flat locally projective models -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (_ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (_ : LocallyProjective K g) (d : ℕ) [SmoothOfRelativeDimension d g]
    (f : X ⟶ X) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (_ : f ≫ g = g) :
    ∃ (I : Type) (W W' : I → Scheme.{0}) (ι : ∀ i, W i ⟶ X) (ι' : ∀ i, W' i ⟶ X)
      (_ : ∀ i, IsOpenImmersion (ι i)) (_ : ∀ i, IsOpenImmersion (ι' i))
      (D : ∀ i, ChartDatum K d (𝟙 X) g (ι i)) (b : ∀ i, W' i ⟶ W i)
      (_ : ∀ i, IsFinite (b i)) (_ : ∀ i, Flat (b i)) (_ : ∀ i, LocallyOfFinitePresentation (b i))
      (_ : ∀ i, TopologicalSpace.NoetherianSpace (W' i)),
      (∀ i, IsPullback (ι' i) (b i) f (ι i)) ∧ (∀ x : X, ∃ i, x ∈ Set.range (ι' i).base) ∧
        ∀ i, ∃ a' : Model (b i ≫ (D i).u), IsFinite a'.p ∧ LocallyProjective K a'.p := by
  classical
  have : Smooth g := SmoothOfRelativeDimension.smooth d g
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian X := {}
  have : SmoothOfRelativeDimension d (𝟙 X ≫ g) := by rw [Category.id_comp]; infer_instance

  have hV : ∀ y : X, ∃ V : X.Opens, IsAffineOpen V ∧ y ∈ V ∧ Nonempty (ChartDatum K d (𝟙 X) g (Scheme.Opens.ι V)) := by
    intro y
    obtain ⟨W₀, ι₀, hι₀, ⟨D₀⟩, hy⟩ := chartDatum_cover K d (𝟙 X) g y
    obtain ⟨_, ⟨V, hVa, rfl⟩, hyV, hVsub⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hy ι₀.isOpenEmbedding.isOpen_range
    have hr : Set.range (Scheme.Opens.ι V).base ⊆ Set.range ι₀.base := by rw [Scheme.Opens.range_ι]; exact hVsub
    let b' := IsOpenImmersion.lift ι₀ (Scheme.Opens.ι V) hr
    have hfac : b' ≫ ι₀ = (Scheme.Opens.ι V) := IsOpenImmersion.lift_fac ι₀ (Scheme.Opens.ι V) hr
    have hD := chartDatum_restrict_nonempty K d (𝟙 X) g ι₀ b' ⟨D₀⟩
    rw [hfac] at hD
    exact ⟨V, hVa, hyV, hD⟩
  choose V hVa hyV hDV using hV
  have hLFT : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine ⟨X, fun y => Scheme.Opens.toScheme (V y), fun y => Scheme.Opens.toScheme (f ⁻¹ᵁ V y), fun y => (Scheme.Opens.ι (V y)),
    fun y => (Scheme.Opens.ι (f ⁻¹ᵁ V y)), fun y => inferInstance, fun y => inferInstance, fun y => (hDV y).some,
    fun y => f ∣_ V y, fun y => inferInstance, fun y => inferInstance, fun y => inferInstance,
    fun y => (Scheme.Opens.ι (f ⁻¹ᵁ V y)).isOpenEmbedding.isInducing.noetherianSpace,
    fun y => (isPullback_morphismRestrict f (V y)).flip, fun x => ⟨f x, ?_⟩, fun y => ?_⟩
  · rw [Scheme.Opens.range_ι]
    exact hyV (f x)
  · let D := (hDV y).some
    have : IsSeparated ((f ∣_ V y ≫ D.u) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) := by
      rw [Category.assoc, D.hu]; infer_instance
    have : IsSeparated (f ∣_ V y ≫ D.u) := IsSeparated.of_comp _
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))))
    have : QuasiCompact ((f ∣_ V y ≫ D.u) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) := by
      rw [Category.assoc, D.hu]; infer_instance
    have : QuasiCompact (f ∣_ V y ≫ D.u) := QuasiCompact.of_comp _
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))))
    have : AlgebraicGeometry.IsReduced (Scheme.Opens.toScheme (f ⁻¹ᵁ V y)) :=
      (AlgebraicGeometry.etale_open_composite_geometry (K := K) (𝟙 (Scheme.Opens.toScheme (f ⁻¹ᵁ V y))) (Scheme.Opens.ι (f ⁻¹ᵁ V y))
        ((Scheme.Opens.ι (f ⁻¹ᵁ V y)) ≫ g)).2.2.2.2.2
    obtain ⟨m, hm, hmp⟩ := exists_finite_locallyProjective_model K
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) (f ∣_ V y ≫ D.u)
    exact ⟨m, hm, hmp⟩

end WeilConjectures.Etale
end

end
