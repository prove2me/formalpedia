-- Prove2me | solution 1 for WeilConjectures.Etale.ShStalk.stalkEquiv_germ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:41:55.517155+00:00
-- url     : https://prove2.me/submissions/f1248d36-7274-4c17-a9f7-86525b27e074

import Mathlib
import Definitions.hex_79.hex_05.Def_WeilConjectures_Etale_ProLimitStalkHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ShStalk.stalkEquiv_germ`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- The stalk isomorphism for $R^qf_*$ on germs -/
theorem _root_.solution (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (j : I₀ s)
    (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) ((bcSys f (D₀ s)).obj j)) G q) :
    stalkEquiv s f q G ((Scheme.pointSmallEtale s).toPresheafFiber ((D₀ s).obj j)
      ((J₀ s).obj j).2 ((higherDirectImage f q).obj G).obj
        ((toHigherDirectImage f q G).app (op ((D₀ s).obj j)) x)) =
      ProLim.mu (c := cY s f) (psh s f) (hpY s f) q G j x := by
  have h1 : (Scheme.pointSmallEtale s).toPresheafFiber ((D₀ s).obj j) ((J₀ s).obj j).2
      ((higherDirectImage f q).obj G).obj ((toHigherDirectImage f q G).app (op ((D₀ s).obj j)) x) =
      (Scheme.pointSmallEtale s).presheafFiber.map (toHigherDirectImage f q G)
        ((Scheme.pointSmallEtale s).toPresheafFiber ((D₀ s).obj j) ((J₀ s).obj j).2
          (relHPre f q G) x) := by
    exact (ConcreteCategory.congr_hom ((Scheme.pointSmallEtale s).toPresheafFiber_naturality
      (toHigherDirectImage f q G) _ _) x).symm
  have h2 : (Functor.Final.colimitIso (J₀ s).op
      ((CategoryOfElements.π (Scheme.pointSmallEtale s).fiber).op ⋙ relHPre f q G)).inv
        ((Scheme.pointSmallEtale s).toPresheafFiber ((D₀ s).obj j) ((J₀ s).obj j).2
          (relHPre f q G) x) =
      colimit.ι (diag s f q G) (op j) x :=
    (ConcreteCategory.comp_apply ((Scheme.pointSmallEtale s).toPresheafFiber ((D₀ s).obj j)
      ((J₀ s).obj j).2 (relHPre f q G)) (Functor.Final.colimitIso (J₀ s).op
        ((CategoryOfElements.π (Scheme.pointSmallEtale s).fiber).op ⋙ relHPre f q G)).inv x).symm.trans
    (ConcreteCategory.congr_hom (Functor.Final.ι_colimitIso_inv (J₀ s).op
      ((CategoryOfElements.π (Scheme.pointSmallEtale s).fiber).op ⋙ relHPre f q G) (op j)) x)
  have h3 : (AddEquiv.ofBijective _ (presheafFiber_toSheafify_bijective s f q G)).symm
      ((Scheme.pointSmallEtale s).presheafFiber.map (toHigherDirectImage f q G)
        ((Scheme.pointSmallEtale s).toPresheafFiber ((D₀ s).obj j) ((J₀ s).obj j).2
          (relHPre f q G) x)) =
      (Scheme.pointSmallEtale s).toPresheafFiber ((D₀ s).obj j) ((J₀ s).obj j).2
          (relHPre f q G) x :=
    (AddEquiv.symm_apply_eq _).2 rfl
  have h4 : fiberEquiv s f q G ((Scheme.pointSmallEtale s).toPresheafFiber ((D₀ s).obj j)
      ((J₀ s).obj j).2 (relHPre f q G) x) = Phi s f q G (colimit.ι (diag s f q G) (op j) x) := by
    rw [← h2, fiberEquiv, AddEquiv.ofBijective_apply]
    exact ConcreteCategory.comp_apply _ _ _
  exact (congrArg (fiberEquiv s f q G) ((congrArg _ h1).trans h3)).trans (h4.trans (Phi_ι s f q G j x))

end WeilConjectures.Etale.ShStalk
end

end
