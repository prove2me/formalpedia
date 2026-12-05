-- Prove2me | solution 1 for WeilConjectures.Etale.nonempty_algEquiv_pi_of_formalSections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:30.456816+00:00
-- url     : https://prove2.me/submissions/7f42b733-c166-4d06-9a4b-0e5604bf05b4

import Mathlib
import Theorems.hex_ed.hex_ca.Thm_WeilConjectures_Etale_isIso_sigmaDesc_of_formalSections
import Theorems.hex_b3.hex_5f.Thm_WeilConjectures_Etale_nonempty_algEquiv_pi_of_isIso_sigmaDesc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nonempty_algEquiv_pi_of_formalSections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

/-- $\Gamma(E,\mathcal O)\cong A[[t]]^r$ -/
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A]
    (U : (Spec (.of (PowerSeries A))).Opens) (hU : Function.Bijective U.ι.appTop)
    (E : U.toScheme.Etale) (r : ℕ) [IsFinite E.hom]
    (h0 : Nonempty (level U 0)) (e0 : Trivialization U E r 0)
    (σ : Fin r → (U.toScheme ⟶ E.left)) (hσ : ∀ i, σ i ≫ E.hom = 𝟙 _)
    (hσ0 : ∀ i, levelInclusion U 0 ≫ σ i = levelSection U E r 0 e0 i) :
    letI : Algebra (PowerSeries A) Γ(E.left, ⊤) := (sectionRingMap (E.hom ≫ U.ι)).toAlgebra
    Nonempty (Γ(E.left, ⊤) ≃ₐ[PowerSeries A] (Fin r → PowerSeries A)) := by
  exact nonempty_algEquiv_pi_of_isIso_sigmaDesc U hU E.hom r σ hσ
    (isIso_sigmaDesc_of_formalSections U E r h0 e0 σ hσ hσ0)

end WeilConjectures.Etale
end

end
