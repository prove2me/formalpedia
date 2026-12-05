-- Prove2me | solution 1 for WeilConjectures.Etale.isConstructibleTorsion_shriek
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:01.617371+00:00
-- url     : https://prove2.me/submissions/9d046aa0-9115-4d4c-b409-e98d795f27f2

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_eb.hex_3e.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy1
import Definitions.hex_64.hex_00.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy1
import Theorems.hex_95.hex_1f.Thm_WeilConjectures_Etale_exists_splitCover_nbhd
import Theorems.hex_4d.hex_e6.Thm_WeilConjectures_Etale_finiteStrata_of_closeds
import Theorems.hex_3d.hex_4e.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_of_etale_local
import Theorems.hex_95.hex_4b.Thm_WeilConjectures_Etale_shriekPreservesFLC_split

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isConstructibleTorsion_shriek`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {U X : Scheme.{u}} (j : U ⟶ X)

variable [Etale j] [IsSeparated j] [QuasiCompact j]

/-- Extension by zero of a finite locally constant sheaf along an étale morphism is constructible -/
theorem _root_.solution [IsLocallyNoetherian X]
    {G : SmallEtaleAbelianSheaf U} (hG : IsFiniteLocallyConstant G) :
    IsConstructibleTorsion ((shriek j).obj G) := by
  intro W
  have : IsAffine W.1.toScheme := W.2
  have : IsNoetherian W.1.toScheme := ⟨⟩
  obtain ⟨S, hS⟩ := exists_stratification_isFinite (pullback.snd j W.1.ι)
  refine ⟨S, fun i ↦ ?_⟩
  have h1 : IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj
      ((shriek (pullback.snd j W.1.ι)).obj
        ((smallEtalePullback (pullback.fst j W.1.ι)).obj G))) :=
    isFiniteLocallyConstant_pullback_shriek _ (S.map i)
      (by have := hS i; exact shriekPreservesFLC_finiteEtale _)
      (isFiniteLocallyConstant_pullback _ hG)
  exact (isFiniteLocallyConstant_iso
    ((smallEtalePullback (S.map i)).mapIso ((shriekBaseChangeIso j W.1.ι).app G))).mpr h1

end WeilConjectures.Etale
end

end
