-- Prove2me | solution 1 for WeilConjectures.Etale.ShStalk.Phi_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:44.305162+00:00
-- url     : https://prove2.me/submissions/bf68091a-9c5c-4300-b73c-cf3f5b3d25f4

import Mathlib
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk
import Theorems.hex_5e.hex_8a.Thm_WeilConjectures_Etale_ProLim_mu_eq_zero
import Theorems.hex_60.hex_4a.Thm_WeilConjectures_Etale_ProLim_mu_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ShStalk.Phi_bijective`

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

/-- Cohomology over the strict henselization is the colimit over étale neighbourhoods -/
theorem _root_.solution (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective (Phi s f q G) := by
  constructor
  · rw [injective_iff_map_eq_zero (Phi s f q G).hom]
    intro z hz
    obtain ⟨j, x, rfl⟩ := colimit_ι_surj s f q G z
    change Phi s f q G _ = 0 at hz
    rw [Phi_ι] at hz
    obtain ⟨j', b, hb⟩ := ProLim.mu_eq_zero (hcY s f) (psh s f) (hpY s f) q G j x hz
    rw [← colimit_ι_res s f q G b, hb, map_zero]
  · intro z
    obtain ⟨j, x, hx⟩ := ProLim.mu_surjective (hcY s f) (psh s f) (hpY s f) q G z
    exact ⟨colimit.ι (diag s f q G) (op j) x, (Phi_ι s f q G j x).trans hx⟩

end WeilConjectures.Etale.ShStalk
end

end
