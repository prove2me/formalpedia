-- Prove2me | solution 1 for WeilConjectures.Etale.levelSectionsEquiv_projection
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:29.557686+00:00
-- url     : https://prove2.me/submissions/d026b0b7-d0cc-4b24-adeb-028a2cd76b3f

import Mathlib
import Definitions.hex_f7.hex_3a.Def_WeilConjectures_Etale_ExistsFormalSectionMapsDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.levelSectionsEquiv_projection`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FiniteFields.Etale
open WeilConjectures.Etale.PuncturedSectionAlgebra
namespace WeilConjectures.Etale.FormalCoverTrivializations

variable {A : Type u} [hA : CommRing A]

lemma levelTransition_quotient (U : (Spec (.of (PowerSeries A))).Opens)
    {m n : ℕ} (h : m ≤ n) :
    levelTransition U h ≫ levelQuotientProjection U n =
      levelQuotientProjection U m ≫ Spec.map (CommRingCat.ofHom (powerProjection A h)) :=
  pullback.lift_snd _ _ _

section Completion
variable {R S : Type u}
  [hR : CommRing R]
  [hS : CommRing S]
  [hRS : Algebra R S]
  {U : (Spec (.of R)).Opens}

end Completion

end WeilConjectures.Etale.FormalCoverTrivializations
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A]

/-- `levelSectionsEquiv` is compatible with the transition maps -/
theorem _root_.solution (U : (Spec (.of (PowerSeries A))).Opens) {m n : ℕ}
    (h : m ≤ n)
    (hθm : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
      (levelQuotientProjection U m).appTop))
    (hθn : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A n))).inv ≫
      (levelQuotientProjection U n).appTop)) (z : powerQuotient A n) :
    levelSectionsEquiv U m hθm (powerProjection A h z) =
      (levelTransition U h).appTop (levelSectionsEquiv U n hθn z) := by
  have key : CommRingCat.ofHom (powerProjection A h) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
        (levelQuotientProjection U m).appTop =
      ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A n))).inv ≫
        (levelQuotientProjection U n).appTop) ≫ (levelTransition U h).appTop := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, levelTransition_quotient, Scheme.Hom.comp_appTop,
      ← Category.assoc ((Scheme.ΓSpecIso _).inv), ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  exact congrArg (fun φ : CommRingCat.of (powerQuotient A n) ⟶ Γ(level U m, ⊤) ↦ φ z) key

end WeilConjectures.Etale
end

end
