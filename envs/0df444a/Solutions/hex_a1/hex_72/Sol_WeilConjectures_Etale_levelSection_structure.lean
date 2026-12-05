-- Prove2me | solution 1 for WeilConjectures.Etale.levelSection_structure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:05.69283+00:00
-- url     : https://prove2.me/submissions/9d8a2ef3-4ea6-466c-8e8d-5542a45492db

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_e6.hex_23.Def_WeilConjectures_Etale_LevelSectionRestrictDefs
import Theorems.hex_82.hex_8c.Thm_WeilConjectures_Etale_comp_chain_structure

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.levelSection_structure`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A]

/-- Level sections over the base -/
theorem _root_.solution (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    (r m : ℕ) (e : Trivialization U E r m) (i : Fin r) :
    levelSection U E r m e i ≫ E.hom ≫ U.ι =
      levelQuotientProjection U m ≫ quotientInclusion (A := A) m := by
  have ha : pullback.fst E.hom (levelInclusion U m) ≫ E.hom =
      pullback.snd E.hom (levelInclusion U m) ≫ levelInclusion U m := pullback.condition
  have hb : e.inv.left ≫ pullback.snd E.hom (levelInclusion U m) = splitProjection (level U m) r :=
    MorphismProperty.Over.w e.inv
  have hc : Sigma.ι (fun _ : Fin r ↦ level U m) i ≫ splitProjection (level U m) r = 𝟙 _ := by
    simp [splitProjection]
  have hd : levelInclusion U m ≫ U.ι = levelQuotientProjection U m ≫ quotientInclusion (A := A) m :=
    pullback.condition
  exact comp_chain_structure _ _ _ _ _ _ _ _ _ _ ha hb hc hd

end WeilConjectures.Etale
end

end
