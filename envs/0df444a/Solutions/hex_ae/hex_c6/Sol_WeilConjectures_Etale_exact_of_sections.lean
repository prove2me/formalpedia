-- Prove2me | solution 1 for WeilConjectures.Etale.exact_of_sections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:01.609183+00:00
-- url     : https://prove2.me/submissions/3ca946ff-cd3f-406e-be7e-9f43d649f9a9

import Mathlib
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exact_of_sections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}

section Exact

variable (S : ShortComplex (Sheaf J AddCommGrpCat.{u + 1}))
  (hinj : ∀ Y, Function.Injective (S.f.hom.app (op Y)))
  (hex : ∀ Y (g : ToType (S.X₂.obj.obj (op Y))), S.g.hom.app (op Y) g = 0 →
    ∃ f, S.f.hom.app (op Y) f = g)

include hinj hex in

/-- A short complex of sheaves exact on sections is exact -/
theorem _root_.solution : S.Exact := by
  have : Mono S.f := mono_of_injective S.f hinj
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun {W'} k hk ↦ kerLift S hinj hex k hk) (fun {W'} k hk ↦ ?_) (fun {W'} k hk m hm ↦ ?_))
  · apply Sheaf.hom_ext
    ext Y x
    exact kerLiftApp_spec S hinj hex k hk Y x
  · apply Sheaf.hom_ext
    ext Y x
    apply hinj Y.unop
    have h1 : S.f.hom.app Y (m.hom.app Y x) = k.hom.app Y x :=
      congrArg (fun φ : W' ⟶ S.X₂ ↦ φ.hom.app Y x) hm
    change S.f.hom.app Y (m.hom.app Y x) = S.f.hom.app Y (kerLiftApp S hinj hex k hk Y x)
    rw [h1, kerLiftApp_spec]

end Exact

end WeilConjectures.Etale
end

end
