-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_field_point_through
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:43.798343+00:00
-- url     : https://prove2.me/submissions/bce53731-b875-418f-b019-224222544041

import Mathlib
import Definitions.hex_55.hex_78.Def_WeilConjectures_Etale_GaloisCech
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Theorems.hex_f5.hex_a3.Thm_WeilConjectures_TraceFormula_Finiteness_exists_eval_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_field_point_through`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K]

/-- Points of an étale scheme over a field come from finite separable extensions -/
theorem _root_.solution {Ω : Type} [Field Ω] (W : (SpecK K).Etale)
    (w : Spec (CommRingCat.of Ω) ⟶ W.left) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : FiniteDimensional K M)
      (_ : Algebra.IsSeparable K M) (φ : etaleObj K M ⟶ W) (w' : Spec (CommRingCat.of Ω) ⟶
        (etaleObj K M).left), w' ≫ φ.left = w := by
  classical
  let y := w default
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  let R := Γ(W.left, V)
  let fV : Spec R ⟶ W.left := hV.fromSpec
  have hrange : Set.range w ⊆ Set.range fV := by
    rintro _ ⟨p, rfl⟩
    rw [hV.range_fromSpec, Subsingleton.elim p default]
    exact hyV
  let w0 := IsOpenImmersion.lift fV w hrange
  have hw0 : w0 ≫ fV = w := IsOpenImmersion.lift_fac _ _ _
  let h : Spec R ⟶ SpecK K := fV ≫ W.hom
  let φ : CommRingCat.of K ⟶ R := Spec.preimage h
  have hφ : Spec.map φ = h := Spec.map_preimage h
  have hEt : AlgebraicGeometry.Etale (Spec.map φ) := by
    rw [hφ]
    have : AlgebraicGeometry.Etale W.hom := W.prop
    show AlgebraicGeometry.Etale (hV.fromSpec ≫ W.hom)
    infer_instance
  have hRE : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).1 hEt
  let _ : Algebra K R := φ.hom.toAlgebra
  have : Algebra.Etale K R := RingHom.etale_algebraMap.mp hRE
  obtain ⟨I, _, Ai, _, _, e, hAi⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K R).1 inferInstance
  let χ0 : R ⟶ CommRingCat.of Ω := Spec.preimage w0
  obtain ⟨i₀, τ, hτ⟩ := exists_eval_comp Ai (χ0.hom.comp e.symm.toRingEquiv.toRingHom)
  let M := Ai i₀
  have : FiniteDimensional K M := (hAi i₀).1
  have : Algebra.IsSeparable K M := (hAi i₀).2
  let ψ : R →ₐ[K] M := (Pi.evalAlgHom K Ai i₀).comp e.toAlgHom
  have hψφ : φ ≫ CommRingCat.ofHom ψ.toRingHom = CommRingCat.ofHom (algebraMap K M) := by
    ext x
    exact ψ.commutes x
  have hcomm : (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ fV) ≫ W.hom = (etaleObj K M).hom := by
    rw [Category.assoc]
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ h = Spec.map _
    rw [← hφ, ← Spec.map_comp, hψφ]
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ fV) hcomm trivial,
    Spec.map (CommRingCat.ofHom τ), ?_⟩
  change Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ fV = w
  rw [← Category.assoc, ← Spec.map_comp, ← hw0]
  congr 1
  have : CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom τ = χ0 := by
    ext x
    have h1 := congrArg (fun f : (∀ i, Ai i) →+* Ω ↦ f (e x)) hτ
    simp only [RingHom.coe_comp, Function.comp_apply] at h1
    change τ (e x i₀) = χ0 x
    refine h1.symm.trans ?_
    simp
  rw [this]
  exact Spec.map_preimage w0

end WeilConjectures.TraceFormula.Finiteness
end

end
