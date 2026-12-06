-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_closedImmersion_univ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T14:58:21.789845+00:00
-- url     : https://prove2.me/submissions/5d27e081-7eff-453a-b6bd-7725f30884bb

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_1f.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosed
import Definitions.hex_8b.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosedHeavy
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_8b.hex_56.Thm_WeilConjectures_TraceFormula_Finiteness_isFiniteLocallyConstant_closedStratification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_closedImmersion_univ`

The Stacks Project, Étale Cohomology, Lemma 59.73.9 (Tag 095R) and Lemma 59.55.3 (Tag 0959). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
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

/-- **Stratified version.** -/
theorem exists_stratification_pushforward_closedImmersion [TopologicalSpace.NoetherianSpace X]
    (S : ConstructibleEtaleStratification Z) {G : SmallEtaleAbelianSheaf Z}
    (hS : ∀ k : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map k)).obj G)) :
    ∃ T : ConstructibleEtaleStratification X, ∀ o : T.ι,
      IsFiniteLocallyConstant ((smallEtalePullback (T.map o)).obj
        ((smallEtalePushforward i).obj G)) :=
  ⟨closedStratification i S, isFiniteLocallyConstant_closedStratification i S hS⟩

end Closed

/-- **`i_*` preserves constructible torsion sheaves** (Stacks 095R) along a closed immersion into a locally Noetherian
scheme, in an arbitrary universe. -/
theorem _root_.solution {Z X : Scheme.{u}}
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i] {G : SmallEtaleAbelianSheaf Z}
    (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion ((smallEtalePushforward i).obj G) := by
  intro U
  have : IsAffine U.1.toScheme := U.2
  have : IsNoetherian U.1.toScheme := ⟨⟩
  let h := IsPullback.of_hasPullback i U.1.ι
  have : IsAffine (pullback i U.1.ι) := isAffine_of_isAffineHom (pullback.snd i U.1.ι)
  have hGP : IsConstructibleTorsion ((smallEtalePullback (pullback.fst i U.1.ι)).obj G) :=
    isConstructibleTorsion_pullback _ hG
  obtain ⟨S, hS⟩ := exists_stratification_of_isAffine hGP
  obtain ⟨T, hT⟩ := exists_stratification_pushforward_closedImmersion
    (pullback.snd i U.1.ι) S hS
  refine ⟨T, fun o ↦ ?_⟩
  exact (isFiniteLocallyConstant_iso
    ((smallEtalePullback (T.map o)).mapIso ((bcIso h).app G))).mpr (hT o)

end WeilConjectures.TraceFormula.Finiteness
