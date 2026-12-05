-- Prove2me | solution 1 for WeilConjectures.Etale.restrBaseChangePlus_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:48.428101+00:00
-- url     : https://prove2.me/submissions/f77c8e96-d62a-41f6-8b7f-31b7266ca0cf

import Mathlib
import Theorems.hex_93.hex_4a.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_hom_eq
import Theorems.hex_df.hex_9f.Thm_WeilConjectures_Etale_restrBaseChangePlus_eq_mate

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrBaseChangePlus_conjugate`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateCube

open TwoSquare

variable {CY CV CX CP CY' CV' CX' CP' : Type*}
  [Category* CY]
  [Category* CV]
  [Category* CX]
  [Category* CP]
  [Category* CY']
  [Category* CV']
  [Category* CX']
  [Category* CP']

end MateCube

section Pseudofunctor

universe u v w w'

variable {S : Type u}
  [Category.{v} S]
  {D : S → Type w}
  [∀ X, Category.{w'} (D X)]
  {P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y)}

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale




namespace WeilConjectures.Etale

open WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

/-- The open restriction base change is conjugate to the exchange of derived pushforwards -/
theorem _root_.solution {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j]
    {i : P' ⟶ P} {u : U' ⟶ U} {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i) :
    conjugateEquiv ((derivedPullPushAdjunction i).comp (restrDerivedAdj j'))
        ((restrDerivedAdj j).comp (derivedPullPushAdjunction u)) (restrBaseChangePlus h).hom =
      (derivedPushExchange h.flip.w).hom := by
  rw [← iterated_mateEquiv_conjugateEquiv (derivedPullPushAdjunction i)
    (derivedPullPushAdjunction u) (restrDerivedAdj j) (restrDerivedAdj j'),
    restrBaseChangePlus_eq_mate, Equiv.apply_symm_apply,
    derivedPushOpenBaseChangeNatIso_hom_eq]
  unfold restrBaseChange
  rw [Equiv.apply_symm_apply]

variable {P X V Y P' X' V' Y' : Scheme.{0}}
  {jP : P ⟶ X}
  [IsOpenImmersion jP]
  {jV : V ⟶ Y}
  [IsOpenImmersion jV]
  {jP' : P' ⟶ X'}
  [IsOpenImmersion jP']
  {jV' : V' ⟶ Y'}
  [IsOpenImmersion jV']
  {v : Y' ⟶ Y}

end WeilConjectures.Etale
end

end
