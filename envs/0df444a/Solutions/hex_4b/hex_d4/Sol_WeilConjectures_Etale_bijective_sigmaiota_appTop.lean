-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_sigmaiota_appTop
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:47.714213+00:00
-- url     : https://prove2.me/submissions/4ecc22bc-a45a-4024-9076-cf50069696c3

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_sigmaiota_appTop`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Global sections of a coproduct -/
theorem _root_.solution {ι : Type} (g : ι → Scheme.{0}) :
    Function.Bijective (fun b : Γ(∐ g, ⊤) ↦ fun i ↦ (Sigma.ι g i).appTop b) := by
  have : PreservesColimitsOfSize.{0, 0} Scheme.Γ.{0}.rightOp :=
    ΓSpec.adjunction.leftAdjoint_preservesColimits
  let F := Discrete.functor g ⋙ Scheme.Γ.rightOp
  have hc := isColimitOfPreserves Scheme.Γ.rightOp (colimit.isColimit (Discrete.functor g))
  have hl := isLimitConeLeftOpOfCocone F hc
  have ht := isLimitOfPreserves (forget CommRingCat) hl
  let eqv := Types.isLimitEquivSections ht
  have key : ∀ b i, (eqv b).val (Opposite.op ⟨i⟩) = (Sigma.ι g i).appTop b := fun b i ↦ rfl
  constructor
  · intro a b hab
    apply eqv.injective
    apply Subtype.ext
    funext j
    obtain ⟨⟨i⟩⟩ := j
    exact (key a i).trans ((congrFun hab i).trans (key b i).symm)
  · intro f
    let s : ((F.leftOp) ⋙ forget CommRingCat).sections := ⟨fun j ↦ f j.unop.as, by
      intro j j' φ
      obtain ⟨⟨i⟩⟩ := j
      obtain ⟨⟨i'⟩⟩ := j'
      have h : i' = i := Discrete.eq_of_hom φ.unop
      subst h
      have hφ : φ = 𝟙 _ := Subsingleton.elim _ _
      subst hφ
      simp only [Functor.map_id]; rfl⟩
    refine ⟨eqv.symm s, funext fun i ↦ ?_⟩
    exact (key _ i).symm.trans
      (congrArg (fun t ↦ t.val (Opposite.op ⟨i⟩)) (eqv.apply_symm_apply s))

end WeilConjectures.Etale
end

end
