-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.isIso_pullback_snd_nu
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:31:23.824567+00:00
-- url     : https://prove2.me/submissions/1b304e72-c939-4e35-b6d6-821bf72c0eaa

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.isIso_pullback_snd_nu`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

section Skeleton

variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

/-- The normalization of the smooth locus is an isomorphism above the smooth locus -/
theorem _root_.solution {W : Scheme.{0}} (j : W ⟶ Z) [IsOpenImmersion j]
    (hj : Set.range j.base ⊆ (c.smoothLocus : Set Z)) : IsIso (pullback.snd (nu c) j) := by
  let f := c.smoothLocus.ι
  have hs : IsIso (pullback.snd f j) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun w ↦ ?_⟩⟩
    have : w ∈ Set.range (pullback.snd f j) := by
      rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
      exact hj ⟨w, rfl⟩
    exact this
  have h1 : IsIso (pullback.snd f j).fromNormalization := by
    have e := (pullback.snd f j).toNormalization_fromNormalization
    have : IsIso ((pullback.snd f j).toNormalization ≫ (pullback.snd f j).fromNormalization) := by
      rw [e]; exact hs
    exact IsIso.of_isIso_comp_left (pullback.snd f j).toNormalization _
  have h2 := f.normalizationPullback_snd j
  have : IsIso (f.normalizationPullback j ≫ pullback.snd (nu c) j) := by
    rw [h2]; exact h1
  exact IsIso.of_isIso_comp_left (f.normalizationPullback j) _

end Skeleton

end WeilConjectures.Etale.CurveCd
end

end
