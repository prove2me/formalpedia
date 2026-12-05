-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_zero_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:04:42.274745+00:00
-- url     : https://prove2.me/submissions/4bec6913-fb54-4bb2-a412-77558201a0ec

import Mathlib
import Theorems.hex_f5.hex_41.Thm_AlgebraicGeometry_section_is_closed_immersion
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_eb.hex_83.Thm_WeilConjectures_Etale_locallyProjective_of_finite_source
import Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec
import Theorems.hex_1d.hex_11.Thm_WeilConjectures_Etale_relativeChartAt_zero_unit_core

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_zero_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

theorem isClosedImmersion_open_of_finite_point {K : Type} [Field K]
    {U P : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Spec (.of K))
    [IsOpenImmersion j] [IsFinite p] : IsClosedImmersion j := by
  let s : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hs : p.base ⁻¹' {s} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim (p x) s)
  have h := p.isDiscrete_preimage_singleton s
  rw [hs] at h
  have : DiscreteTopology P := isDiscrete_univ_iff.mp h
  exact IsClosedImmersion.of_isPreimmersion j (isClosed_discrete _)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false

set_option Elab.async false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Normalization of the dimension-zero chart trace at an isomorphism: the trace is inverse to the unit -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (MvPolynomial (Fin 0) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))) (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of K)} [IsIso f] (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) = f)
    (c : Model f) (hc : LocallyProjective K c.p) [IsClosedImmersion c.j] (ν : ℕ) :
    (relativeChartAt ℓ hℓ K 0 u a ha C hC hf c hc).app ν ≫
      (smallEtalePullbackPushforwardAdjunction (c.j ≫ c.p)).unit.app ((CurveTr.Dsh ℓ (Spec (.of K))).obj ν) ≫
      (smallEtalePushforward (c.j ≫ c.p)).map (constIso (c.j ≫ c.p) ((CurveTr.Lseq ℓ).obj ν)).hom =
    (((higherDirectImageZeroIso c.p).hom.app ((shriek c.j).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforward c.p).map ((ShriekFin.clopenIso c.j).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforwardComp c.j c.p).hom.app ((CurveTr.Dsh ℓ X).obj ν) :
        (higher c (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _)) := by

  have hπ : (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K)))) = (relativePolynomialZeroIso K).inv :=
    (Iso.hom_comp_eq_id _).1 (relativePolynomialZeroIso_over K)
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K)))) := by rw [hπ]; infer_instance
  have : IsIso u := by
    have : u = f ≫ inv (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K)))) := by rw [← hf, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [this]; infer_instance
  have : IsIso (a.j ≫ a.p) := by rw [a.fac]; infer_instance
  have : IsIso (C.j ≫ C.p) := by rw [C.fac]; infer_instance
  have : IsIso (c.j ≫ c.p) := by rw [c.fac]; infer_instance
  have : IsFinite (a.p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))) := inferInstance
  have : IsClosedImmersion a.j := isClosedImmersion_open_of_finite_point a.j (a.p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K)))))
  have : IsSeparated (C.p ≫ inv (C.j ≫ C.p) ≫ C.j ≫ C.p) := inferInstance
  have : IsClosedImmersion C.j := by
    refine section_is_closed_immersion (C.p ≫ inv (C.j ≫ C.p)) C.j ?_
    rw [← Category.assoc, IsIso.hom_inv_id]
  have : IsFinite ((a.p ≫ C.j) ≫ C.p) := by
    rw [Category.assoc, C.fac]; infer_instance
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : LocallyOfFiniteType C.p := inferInstance
  have : LocallyOfFiniteType c.p := inferInstance
  have : IsSeparated C.p := inferInstance
  have : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin 0) K))) := inferInstance
  have : IsLocallyNoetherian (Spec (.of K)) := inferInstance
  have : ∀ x, ((lerayShriekAb a.j a.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ a.j a.p x
  have : SmoothOfRelativeDimension 0 (C.j ≫ C.p) := C.fac.symm ▸ relativePolynomial_smooth K 0
  have hdC (s : Spec (.of K)) : topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ (0 : ℕ) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C.j ≫ C.p) 0 s
  have hda (y : Spec (.of (MvPolynomial (Fin 0) K))) :
      topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    rw [a.fac]
    have hdis := u.isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥(u.base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p := by
    rw [c.fac, a.fac, Category.assoc, C.fac, hf]
  have hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin 0) K)), ⊤)) := isUnit_natCast ((Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K)))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap K K)))) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K K))) ℓ hℓ
  have hrk : LocallyProjective K (a.p ≫ C.j) := locallyProjective_of_finite_source K (a.p ≫ C.j) C.p
  have hp₀ : LocallyProjective K ((a.p ≫ C.j) ≫ C.p) :=
    locallyProjective_of_finite_spec K K ((a.p ≫ C.j) ≫ C.p)
  exact WeilConjectures.Etale.relativeChartAt_zero_unit_core ℓ hℓ K u a ha C hC hf c hc hfac hdC hda hY hS hrk hp₀ ν

end WeilConjectures.Etale
end

end
