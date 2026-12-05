-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isIso_relFrob
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:11:14.305021+00:00
-- url     : https://prove2.me/submissions/516be2b3-dd1b-4b15-a608-41c49eccbdb9

import Mathlib
import Theorems.hex_57.hex_bf.Thm_WeilConjectures_TraceFormula_Finiteness_frob_apply
import Theorems.hex_96.hex_01.Thm_WeilConjectures_TraceFormula_Finiteness_universallyInjective_frob
import Theorems.hex_2d.hex_a5.Thm_AlgebraicGeometry_isOpenImmersion_of_etale_of_universallyInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isIso_relFrob`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

variable {p}

/-- The relative Frobenius of an étale morphism is an isomorphism -/
theorem _root_.solution {N : ℕ} {U S : Scheme.{0}} (e : U ⟶ S) [Etale e]
    {fS : S ⟶ Spec (.of (ZMod p))} {FU : U ⟶ U} {FS : S ⟶ S} (hU : IsFrobPow p N (e ≫ fS) FU)
    (hS : IsFrobPow p N fS FS) :
    IsIso (pullback.lift FU e (frob_naturality e rfl hU hS) : U ⟶ pullback e FS) := by
  set R := (pullback.lift FU e (frob_naturality e rfl hU hS) : U ⟶ pullback e FS)
  have hfst : R ≫ pullback.fst e FS = FU := pullback.lift_fst _ _ _
  have hsnd : R ≫ pullback.snd e FS = e := pullback.lift_snd _ _ _
  have : Etale (pullback.snd e FS) := MorphismProperty.pullback_snd _ _ ‹Etale e›
  have : Etale (R ≫ pullback.snd e FS) := by rw [hsnd]; infer_instance
  have : Etale R := Etale.of_comp R (pullback.snd e FS)
  have hUI := universallyInjective_frob hU
  have : UniversallyInjective R := by
    refine ((tfae_universallyInjective R).out 0 1).2 fun K hK a b hab ↦ ?_
    have h' := congrArg (· ≫ pullback.fst e FS) hab
    simp only [Category.assoc, hfst] at h'
    have hI : ∀ (K : Type) [Field K], Function.Injective (fun t : Spec (.of K) ⟶ U ↦ t ≫ FU) :=
      ((tfae_universallyInjective FU).out 0 1).mp hUI
    exact @hI K hK a b h'
  have : UniversallyInjective FS := universallyInjective_frob hS
  have : UniversallyInjective (pullback.fst e FS) :=
    MorphismProperty.pullback_fst (P := @UniversallyInjective) _ _ inferInstance
  have : Surjective R := by
    refine ⟨fun z ↦ ⟨pullback.fst e FS z, (pullback.fst e FS).injective ?_⟩⟩
    rw [← Scheme.Hom.comp_apply, hfst, frob_apply hU]
  have : IsOpenImmersion R := isOpenImmersion_of_etale_of_universallyInjective R
  exact (isIso_iff_isOpenImmersion_and_surjective R).2 ⟨inferInstance, inferInstance⟩

variable (p)

variable {p}

end WeilConjectures.TraceFormula.Finiteness
end

end
