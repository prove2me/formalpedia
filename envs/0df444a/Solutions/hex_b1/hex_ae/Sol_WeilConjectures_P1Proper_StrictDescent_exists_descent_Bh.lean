-- Prove2me | solution 1 for WeilConjectures.P1Proper.StrictDescent.exists_descent_Bh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:31.434899+00:00
-- url     : https://prove2.me/submissions/8909001e-ad06-4a01-84c7-3652333d1f1d

import Mathlib
import Definitions.hex_e9.hex_b7.Def_WeilConjectures_P1Proper_StrictDescentProper
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_f8.hex_f0.Thm_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.StrictDescent.exists_descent_Bh`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.P1Proper.LimitDescent

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))

variable {s}

/-- Proper schemes over the strict henselization descend to a henselized neighbourhood -/
theorem _root_.solution [IsNoetherianRing A] (X : Scheme.{0})
    (f : X ⟶ Spec (CommRingCat.of (OSh s))) [IsProper f] :
    ∃ (N : ANbhd s) (X' : Scheme.{0}) (f' : X' ⟶ Spec (CommRingCat.of N.Bh)) (_ : IsProper f')
      (a : X ⟶ X'), IsPullback a f f' (Spec.map (CommRingCat.ofHom N.toOShh.toRingHom)) := by
  have : LocallyOfFinitePresentation f := inferInstance
  obtain ⟨T, hT, -, X₀, f₀, π, -, -, -, sq⟩ :=
    exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation (A₀ := ℤ) (A := OSh s) f ∅
  obtain ⟨N, θ, hθ⟩ := exists_factor_subalgebra s T hT
  let u : T →+* N.B := (algebraMap N.R N.B).comp θ
  have hu : Spec.map (CommRingCat.ofHom (algebraMap T (OSh s))) =
      Spec.map (CommRingCat.ofHom N.toOSh) ≫ Spec.map (CommRingCat.ofHom u) := by
    rw [specMap_comp_specMap]
    congr 2
    rw [← RingHom.comp_assoc, N.toOSh_comp, hθ]
    rfl

  have sq'' := isPullback_descend sq (Spec.map (CommRingCat.ofHom u)) _ hu
  have : IsProper (pullback.snd f₀ (Spec.map (CommRingCat.ofHom u))) := by
    have := IsProper.descendsAlong_surjective_inf_flat_inf_quasiCompact
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsProper) sq''.flip
      (surjective_flat_qc_toOSh N) ‹IsProper f›

  have sq' := isPullback_descend sq'' (Spec.map (CommRingCat.ofHom (algebraMap N.B N.Bh))) _
    (specMap_toOSh_eq N)
  exact ⟨N, _, _, MorphismProperty.pullback_snd _ _ ‹_›, _, sq'⟩

end WeilConjectures.P1Proper.StrictDescent
end

end
