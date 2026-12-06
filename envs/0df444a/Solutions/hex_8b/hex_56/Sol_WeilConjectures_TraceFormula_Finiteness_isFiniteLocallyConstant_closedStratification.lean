-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_closedStratification
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T14:54:39.3603+00:00
-- url     : https://prove2.me/submissions/f2981c9b-6bdc-4dbb-8cf2-9a2aa3afb114

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_1f.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_closedStratification`

The Stacks Project, Étale Cohomology, Lemma 59.55.3 (Tag 0959). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Closed

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- `i_* G` is finite locally constant on the strata of the stratification of `X` induced by `S` and the open
complement (Stacks 0959: pushforward along a finite morphism commutes with base change). -/
theorem _root_.solution [TopologicalSpace.NoetherianSpace X]
    (S : ConstructibleEtaleStratification Z) {G : SmallEtaleAbelianSheaf Z}
    (hS : ∀ k : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map k)).obj G))
    (o : (closedStratification i S).ι) :
    IsFiniteLocallyConstant ((smallEtalePullback ((closedStratification i S).map o)).obj
      ((smallEtalePushforward i).obj G)) := by
  cases o with
  | none =>
    change IsFiniteLocallyConstant ((smallEtalePullback (jCompl i)).obj
      ((smallEtalePushforward i).obj G))
    have hz : IsZero ((smallEtalePullback (jCompl i)).obj ((smallEtalePushforward i).obj G)) :=
      (isZero_restr_pushforward (jCompl i) i G).of_iso
        ((restrIsoPullback (jCompl i)).app _).symm
    exact (isFiniteLocallyConstant_iso hz.isoZero).mpr (isFiniteLocallyConstant_zero _)
  | some k =>
    change IsFiniteLocallyConstant ((smallEtalePullback (S.map k ≫ i)).obj
      ((smallEtalePushforward i).obj G))
    let e : (smallEtalePullback (S.map k ≫ i)).obj ((smallEtalePushforward i).obj G) ≅
        (smallEtalePullback (S.map k)).obj G :=
      (smallEtalePullbackComp (S.map k) i).app _ ≪≫
        (smallEtalePullback (S.map k)).mapIso
          (asIso ((smallEtalePullbackPushforwardAdjunction i).counit.app G))
    exact (isFiniteLocallyConstant_iso e).mpr (hS k)

end Closed

end WeilConjectures.TraceFormula.Finiteness
