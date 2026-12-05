-- Prove2me | solution 1 for WeilConjectures.Etale.isUnramifiedAt_adjoinRoot_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:03.767852+00:00
-- url     : https://prove2.me/submissions/2e008393-5a90-4d00-994b-7c9e7cbc89a0

import Mathlib
import Definitions.hex_59.hex_a9.Def_WeilConjectures_Etale_IsUnramifiedAtAdjoinRootUniformizerDefs
import Theorems.hex_f3.hex_02.Thm_WeilConjectures_Etale_isUnramifiedAt_of_isUnramifiedAt_of_map_le
import Theorems.hex_40.hex_90.Thm_AdjoinRoot_etale_and_finite_X_pow_sub_C_of_isUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnramifiedAt_adjoinRoot_uniformizer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing Polynomial

namespace WeilConjectures.Etale

/-- $B'$ is unramified over $A_1$ at its maximal ideals -/
theorem _root_.solution
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [Algebra.EssFiniteType A B]
    (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB})
    (e : ℕ) (he : IsUnit (e : B)) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
    [(maximalIdeal B).LiesOver (maximalIdeal A)]
    (hsepAB : letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
      Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField)
    (Q : Ideal (AdjoinRoot (X ^ e - C (w : B)))) [Q.IsMaximal] :
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Algebra.IsUnramifiedAt (AdjoinRoot (X ^ e - C π)) Q := by
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  have hnt : Nontrivial B := inferInstance
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  obtain ⟨hEt, hFin⟩ := AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit e (w : B) he w.isUnit
  have htow : IsScalarTower A (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      show algebraMap A _ a = adjoinRootUniformizerMap π πB e w hw (algebraMap A _ a)
      simp [adjoinRootUniformizerMap, AdjoinRoot.algebraMap_eq]
  have hEB' : Algebra.EssFiniteType A (AdjoinRoot (X ^ e - C (w : B))) :=
    Algebra.EssFiniteType.comp A B _
  have hE1 : Algebra.EssFiniteType (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) :=
    Algebra.EssFiniteType.of_comp A _ _
  have hQB : Q.LiesOver (maximalIdeal B) :=
    ⟨(IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under B Q)).symm⟩
  have hUB : Algebra.IsUnramifiedAt B Q :=
    Algebra.FormallyUnramified.comp B (AdjoinRoot (X ^ e - C (w : B))) _
  set t := AdjoinRoot.root (X ^ e - C (w : B)) with ht
  have htu : IsUnit t := by
    have hr : t ^ e = AdjoinRoot.of _ (w : B) := by
      have := AdjoinRoot.eval₂_root (X ^ e - C (w : B))
      simpa [sub_eq_zero] using this
    exact (isUnit_pow_iff he0).1 (hr ▸ (w.isUnit.map _))
  have hφ : algebraMap (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B)))
      (AdjoinRoot.root _) = AdjoinRoot.of _ πB * t := by
    show adjoinRootUniformizerMap π πB e w hw _ = _
    simp [adjoinRootUniformizerMap, t]
  have hπBQ : AdjoinRoot.of (X ^ e - C (w : B)) πB ∈ Q := by
    have : πB ∈ Q.under B := by
      rw [← Ideal.LiesOver.over (P := Q) (p := maximalIdeal B), hπB]
      exact Ideal.mem_span_singleton_self πB
    simpa [AdjoinRoot.algebraMap_eq] using this
  have hroot : AdjoinRoot.root (X ^ e - C π) ∈ Q.under (AdjoinRoot (X ^ e - C π)) := by
    rw [Ideal.mem_comap, hφ]
    exact Q.mul_mem_right _ hπBQ
  refine isUnramifiedAt_of_isUnramifiedAt_of_map_le (Q.under (AdjoinRoot (X ^ e - C π)))
    (maximalIdeal B) Q ?_ ?_
  · rw [hπB, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    rw [hb]
    obtain ⟨u, hu⟩ := htu
    have hb' : AdjoinRoot.of (X ^ e - C (w : B)) πB =
        algebraMap (AdjoinRoot (X ^ e - C π)) _ (AdjoinRoot.root _) * ↑u⁻¹ := by
      rw [hφ, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [IsScalarTower.algebraMap_apply B (AdjoinRoot (X ^ e - C (w : B))) (Localization.AtPrime Q),
      AdjoinRoot.algebraMap_eq, hb', map_mul,
      ← IsScalarTower.algebraMap_apply]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hroot)
  · have : IsScalarTower A (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) := htow
    have hQA : Q.LiesOver (maximalIdeal A) := Ideal.LiesOver.trans Q (maximalIdeal B) (maximalIdeal A)
    have hPA : (Q.under (AdjoinRoot (X ^ e - C π))).LiesOver (maximalIdeal A) :=
      ⟨by rw [Ideal.under_under]; exact hQA.over⟩
    let _ := Localization.AtPrime.algebraOfLiesOver (Q.under (AdjoinRoot (X ^ e - C π))) Q
    let _ := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
    let _ := Localization.AtPrime.algebraOfLiesOver (maximalIdeal B) Q
    let _ := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) Q
    let _ := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (Q.under (AdjoinRoot (X ^ e - C π)))
    have : Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField := hsepAB
    have : Algebra.IsSeparable (maximalIdeal B).ResidueField Q.ResidueField := inferInstance
    have : Algebra.IsSeparable (maximalIdeal A).ResidueField Q.ResidueField :=
      Algebra.IsSeparable.trans (F := (maximalIdeal A).ResidueField) (E := (maximalIdeal B).ResidueField)
        (K := Q.ResidueField)
    exact Algebra.isSeparable_tower_top_of_isSeparable (maximalIdeal A).ResidueField
      (Q.under (AdjoinRoot (X ^ e - C π))).ResidueField Q.ResidueField

end WeilConjectures.Etale

end
