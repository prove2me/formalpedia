-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.frob_appTop_spec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:08:42.864172+00:00
-- url     : https://prove2.me/submissions/707f3f7f-e5bf-465c-ad70-22668bb72b29

import Mathlib
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.frob_appTop_spec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

/-- The Frobenius of an affine scheme on global sections -/
theorem _root_.solution {N : ℕ} {C : CommRingCat.{0}} [Nontrivial C]
    {f : Spec C ⟶ Spec (.of (ZMod p))} {F : Spec C ⟶ Spec C} (hF : IsFrobPow p N f F) (c : C) :
    F.appTop ((Scheme.ΓSpecIso C).inv c) = (Scheme.ΓSpecIso C).inv (c ^ p ^ N) := by
  let ψ := Spec.preimage f
  let _ : Algebra (ZMod p) C := ψ.hom.toAlgebra
  have : CharP C p := charP_of_injective_algebraMap (algebraMap (ZMod p) C).injective p
  have h1 := hF.2 C (𝟙 _) (by rw [Category.id_comp]; exact (Spec.map_preimage f).symm)
  rw [Category.comp_id, Category.id_comp] at h1
  rw [← h1]
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso C).hom).injective
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply,
    Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  change iterateFrobenius (↑C) p N c = c ^ p ^ N
  rw [iterateFrobenius_def]

section Sandwich

variable {N : ℕ}
  {X X' : Scheme.{0}}
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

end Sandwich

section Main

variable {X Y X' Y' : Scheme.{u}}
  {f : Y ⟶ X}
  {f' : Y' ⟶ X'}
  [QuasiCompact f]
  [QuasiSeparated f]
  [QuasiCompact f']
  [QuasiSeparated f']

end Main

end WeilConjectures.TraceFormula.Finiteness
end

end
