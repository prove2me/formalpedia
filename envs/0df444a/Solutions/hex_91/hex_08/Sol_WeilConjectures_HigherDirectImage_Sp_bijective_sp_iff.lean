-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Sp.bijective_sp_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:37.733+00:00
-- url     : https://prove2.me/submissions/f07fd71e-1a12-4cfa-9fbd-457ca93e4c14

import Mathlib
import Theorems.hex_9d.hex_12.Thm_WeilConjectures_HigherDirectImage_Sp_stalk_sp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Sp.bijective_sp_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.Etale.CohPb

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- Specialization on $R^qf_*$ and the pullback `PhiSp` -/
theorem _root_.solution (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective (sp α ((higherDirectImage f q).obj G)) ↔
      Function.Bijective (PhiSp α f q G) := by
  have h : (stalkEquiv t f q G) ∘ (sp α ((higherDirectImage f q).obj G)) =
      (PhiSp α f q G) ∘ (stalkEquiv s f q G) := funext (stalk_sp α f q G)
  constructor
  · intro hb
    have h2 : Function.Bijective ((PhiSp α f q G) ∘ (stalkEquiv s f q G)) :=
      h ▸ (stalkEquiv t f q G).bijective.comp hb
    exact (Function.Bijective.of_comp_iff _ (stalkEquiv s f q G).bijective).1 h2
  · intro hb
    have h2 : Function.Bijective ((stalkEquiv t f q G) ∘ (sp α ((higherDirectImage f q).obj G))) :=
      h ▸ hb.comp (stalkEquiv s f q G).bijective
    exact (Function.Bijective.of_comp_iff' (stalkEquiv t f q G).bijective _).1 h2

end WeilConjectures.HigherDirectImage.Sp
end

end
