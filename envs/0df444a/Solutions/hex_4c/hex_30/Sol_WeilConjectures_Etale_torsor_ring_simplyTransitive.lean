-- Prove2me | solution 1 for WeilConjectures.Etale.torsor_ring_simplyTransitive
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:22.938182+00:00
-- url     : https://prove2.me/submissions/c16639c0-5404-4711-b103-068262f41d05

import Mathlib
import Theorems.hex_a0.hex_c0.Thm_WeilConjectures_Etale_torsorPoint_act
import Theorems.hex_f0.hex_19.Thm_WeilConjectures_Etale_torsorPoint_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.torsor_ring_simplyTransitive`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

variable {S : Type} [CommRing S] {M : Type*} [AddCommGroup M]

/-- The torsor group acts simply transitively on geometric points -/
theorem _root_.solution (P : FEtTorsor (Spec (.of S)) M) (Ω : Type) [Field Ω]
    (ι : S →+* Ω) :
    letI : Algebra S Γ(P.E, ⊤) := (sectionRingMap P.p).toAlgebra
    letI : Algebra S Ω := ι.toAlgebra
    Module.Finite S Γ(P.E, ⊤) ∧ Algebra.Etale S Γ(P.E, ⊤) ∧
      ∀ φ ψ : Γ(P.E, ⊤) →ₐ[S] Ω, ∃! m : M, ψ = φ.comp (torsorRingAut P m).toAlgHom := by
  letI : Algebra S Γ(P.E, ⊤) := (sectionRingMap P.p).toAlgebra
  letI : Algebra S Ω := ι.toAlgebra
  haveI : IsAffine P.E := isAffine_of_isAffineHom P.p
  have hiso : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of S)).inv
  have hfinTop : P.p.appTop.hom.Finite := Scheme.Hom.finite_appTop P.p
  have hetTop : P.p.appTop.hom.Etale :=
    HasRingHomProperty.appTop (P := @AlgebraicGeometry.Etale) P.p P.etale_p
  have hfin : (sectionRingMap P.p).Finite :=
    RingHom.Finite.comp hfinTop (RingHom.Finite.of_surjective _ hiso.2)
  have het : (sectionRingMap P.p).Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective hiso) hetTop
  refine ⟨hfin, RingHom.etale_algebraMap.mp het, fun φ ψ ↦ ?_⟩

  have hbase : ∀ χ : Γ(P.E, ⊤) →ₐ[S] Ω,
      torsorPoint P χ.toRingHom ≫ P.p = Spec.map (CommRingCat.ofHom
        (ι.comp (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom)) ≫
          (Spec (CommRingCat.of S)).isoSpec.inv := by
    intro χ
    rw [torsorPoint, Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc,
      ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    ext s
    obtain ⟨t, rfl⟩ := hiso.2 s
    change χ (P.p.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom t)) =
      ι ((Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom t))
    have h1 : χ (algebraMap S Γ(P.E, ⊤) t) = algebraMap S Ω t := χ.commutes t
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom t) = t := by
      change ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫
        (Scheme.ΓSpecIso (CommRingCat.of S)).hom).hom t = t
      rw [Iso.inv_hom_id]
      rfl
    rw [h2]
    exact h1
  obtain ⟨m, hm⟩ := P.trans (Spec (.of Ω)) inferInstance (torsorPoint P φ.toRingHom)
    (torsorPoint P ψ.toRingHom) ((hbase φ).trans (hbase ψ).symm)
  refine ⟨m, ?_, fun m' hm' ↦ ?_⟩
  · rw [torsorPoint_act] at hm
    have := torsorPoint_injective P hm
    ext x
    exact congrArg (fun f : Γ(P.E, ⊤) →+* Ω ↦ f x) this
  · have h1 : torsorPoint P ψ.toRingHom = torsorPoint P φ.toRingHom ≫ P.act m' := by
      rw [torsorPoint_act, hm']
      rfl
    have h2 : (torsorPoint P φ.toRingHom ≫ P.act m') ≫ P.act (m - m') =
        torsorPoint P φ.toRingHom ≫ P.act m' := by
      rw [Category.assoc, ← P.act_add, add_sub_cancel, ← hm, ← h1]
    have := P.free (Spec (.of Ω)) inferInstance _ (m - m') h2
    exact (sub_eq_zero.mp this).symm

end WeilConjectures.Etale
end

end
