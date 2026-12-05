-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.isFinite_fromNormalization_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:32.247895+00:00
-- url     : https://prove2.me/submissions/78f82e6d-1fce-4066-8436-b7499bfb54c3

import Mathlib
import Theorems.hex_79.hex_53.Thm_WeilConjectures_TraceFormula_Finiteness_finite_integralClosure_of_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.isFinite_fromNormalization_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

theorem finite_integralClosure_sections' (k : Type) [Field k] (B : Type) [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of B))
    [LocallyOfFiniteType g] {X : Scheme.{0}} (f : X ⟶ Y) [IsReduced X]
    [LocallyOfFiniteType f] [QuasiCompact f] {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) := by
  let _ := (f.app U).hom.toAlgebra

  have hB : (algebraMap k B).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have h1 : (g.appLE ⊤ U le_top).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) g inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _
  have h2 : (Scheme.ΓSpecIso (.of B)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.symm.surjective
  let φ0 : k →+* Γ(Y, U) :=
    (g.appLE ⊤ U le_top).hom.comp ((Scheme.ΓSpecIso (.of B)).inv.hom.comp (algebraMap k B))
  have hφ0 : φ0.FiniteType := h1.comp (h2.comp hB)
  let _ := φ0.toAlgebra
  have : Algebra.FiniteType k Γ(Y, U) := hφ0

  obtain ⟨Us, hUs, hfin, heq⟩ := X.isBasis_affineOpens.exists_finite_of_isCompact
    (f.isCompact_preimage hU.isCompact)
  have : Finite Us := hfin.to_subtype
  have hle : ∀ V : Us, V.1 ≤ f ⁻¹ᵁ U := fun V ↦ heq ▸ le_sSup V.2
  let _ : ∀ V : Us, Algebra Γ(Y, U) Γ(X, V.1) := fun V ↦
    (f.appLE U V.1 (hle V)).hom.toAlgebra
  have : ∀ V : Us, Algebra.FiniteType Γ(Y, U) Γ(X, V.1) := fun V ↦
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance ⟨U, hU⟩
      ⟨V.1, hUs V.2⟩ (hle V)
  let φ : ∀ V : Us, Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, U)] Γ(X, V.1) := fun V ↦
    { (X.presheaf.map (homOfLE (hle V)).op).hom with
      commutes' := fun r ↦ by
        change (X.presheaf.map (homOfLE (hle V)).op).hom ((f.app U).hom r) =
          (f.appLE U V.1 (hle V)).hom r
        rw [← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map] }
  refine finite_integralClosure_of_injective k Γ(Y, U) Γ(X, f ⁻¹ᵁ U)
    (fun V : Us ↦ Γ(X, V.1)) φ fun s t h ↦ ?_
  exact X.sheaf.eq_of_locally_eq' (fun V : Us ↦ V.1) (f ⁻¹ᵁ U) (fun V ↦ homOfLE (hle V))
    (by rw [heq, sSup_eq_iSup']) s t h

/-- Normalization of schemes of finite type is finite -/
theorem _root_.solution (k : Type) [Field k] (B : Type) [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of B))
    [LocallyOfFiniteType g] {X : Scheme.{0}} (f : X ⟶ Y) [IsReduced X] [LocallyOfFiniteType f]
    [QuasiCompact f] [QuasiSeparated f] : IsFinite f.fromNormalization := by
  rw [isFinite_iff]
  refine ⟨inferInstance, fun U hU ↦ ?_⟩
  rw [Scheme.Hom.fromNormalization_app f hU, CommRingCat.hom_comp]
  refine RingHom.Finite.comp ?_ ?_
  · exact RingHom.Finite.of_surjective _
      (f.normalizationObjIso hU).commRingCatIsoToRingEquiv.symm.surjective
  · let _ := (f.app U).hom.toAlgebra
    rw [CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    exact finite_integralClosure_sections' k B g f hU

end WeilConjectures.PoincareDuality.FundSucc
end

end
