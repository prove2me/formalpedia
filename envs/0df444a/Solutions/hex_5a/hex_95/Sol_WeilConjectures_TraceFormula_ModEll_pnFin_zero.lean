-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.pnFin_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:44:26.979482+00:00
-- url     : https://prove2.me/submissions/275d12d9-c5cc-4b51-b745-8d26b7dd2b9c

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_68.hex_08.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy3
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup
import Theorems.hex_6e.hex_6e.Thm_WeilConjectures_TraceFormula_Finiteness_genericSepFactorHyp
import Theorems.hex_73.hex_47.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.pnFin_zero`

SGA 4, Exp. XIV, 1.2; The Stacks Project, Étale Cohomology, Proposition 59.54.2 (Tag 03QC). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

section Lemmas

variable {ℓ}

end Lemmas

section Induction

variable {ℓ} (hrad : RadicialPushforwardHyp.{0}) (hc : RqConstrHyp ℓ) (hv : RqVanishHyp ℓ)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)

include hrad in
/-- **The case `N = 0`** (SGA 4 XIV 1.2): `π : ℙ⁰_Ω ⟶ Spec Ω` is finite, so `H^i(ℙ⁰, G) = H^i(Spec Ω, π_* G)`
(Leray, Stacks 03QC), which vanishes for `i > 0` (`Ω` separably closed) and is finite for `i = 0` (`π_* G` constructible). -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf (PS Ω 0)) (hG : IsConstructibleTorsion G)
    (i : ℕ) : Finite (G.H i) := by
  let π := ProjSpace.π Ω 0
  have hG' : IsConstructibleTorsion ((smallEtalePushforward π).obj G) :=
    isConstructibleTorsion_pushforward_finite hrad genericSepFactorHyp π hG
  have e := (HFiniteEquiv π G i).toEquiv
  have h : Finite (((smallEtalePushforward π).obj G).H i) := by
    rcases i with _ | i
    · exact CurveTrace.finite_H_zero_constructible_field hG'
    · have : Subsingleton (((smallEtalePushforward π).obj G).H (i + 1)) :=
        inferInstanceAs (Subsingleton (SmallEtaleCohomology (SK Ω) _ (i + 1)))
      infer_instance
  exact Finite.of_equiv _ e

end Induction

end WeilConjectures.TraceFormula.ModEll
