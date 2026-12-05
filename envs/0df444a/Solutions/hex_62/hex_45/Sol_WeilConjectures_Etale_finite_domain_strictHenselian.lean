-- Prove2me | solution 1 for WeilConjectures.Etale.finite_domain_strictHenselian
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:31.744164+00:00
-- url     : https://prove2.me/submissions/1876cc12-77f8-4b68-8719-22a62499ca7b

import Mathlib
import Theorems.hex_d3.hex_40.Thm_HenselianLocalRing_isLocalRing_of_isDomain_of_moduleFinite
import Theorems.hex_18.hex_fe.Thm_HenselianLocalRing_of_moduleFinite_of_isLocalRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_domain_strictHenselian`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.Etale

/-- A finite domain over a strictly henselian local ring is strictly henselian local -/
theorem _root_.solution
    (A C : Type) [ringA : CommRing A] [henselA : HenselianLocalRing A]
    [sepA : IsSepClosed (ResidueField A)] [ringC : CommRing C]
    [domainC : IsDomain C] [algAC : Algebra A C] [finiteC : Module.Finite A C] :
    ∃ (localC : IsLocalRing C), letI localCInst : IsLocalRing C := localC
      ∃ (_henselC : HenselianLocalRing C), IsSepClosed (ResidueField C) := by
  have localC : IsLocalRing C := HenselianLocalRing.isLocalRing_of_isDomain_of_moduleFinite (R := A)
  refine ⟨localC, HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := A), ?_⟩
  have : Algebra.IsIntegral A C := Algebra.IsIntegral.of_finite A C
  have hcomap : (maximalIdeal C).comap (algebraMap A C) = maximalIdeal A :=
    have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) (maximalIdeal C)
    IsLocalRing.eq_maximalIdeal this
  have : IsLocalHom (algebraMap A C) :=
    ((IsLocalRing.local_hom_TFAE (algebraMap A C)).out 0 4).mpr hcomap
  have : Module.Finite (ResidueField A) (ResidueField C) := inferInstance
  have : Algebra.IsAlgebraic (ResidueField A) (ResidueField C) :=
    Algebra.IsAlgebraic.of_finite _ _
  exact Algebra.IsAlgebraic.isSepClosed (F := ResidueField A)

end WeilConjectures.Etale
end

end
