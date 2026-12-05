-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.PNHc.isConstructibleTorsion_shriek_of_isAffine_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:53:32.408702+00:00
-- url     : https://prove2.me/submissions/33c5b8ec-7426-478a-a999-caf1ef71a3f2

import Mathlib
import Definitions.hex_c1.hex_34.Def_WeilConjectures_TraceFormula_CorollaryPNHcConstrHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.PNHc.isConstructibleTorsion_shriek_of_isAffine_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

variable [QuasiSeparatedSpace X] [CompactSpace U]

/-- Extension by zero from an affine open preserves constructible torsion sheaves -/
theorem _root_.solution [IsAffine U] {G : SmallEtaleAbelianSheaf U}
    (hG : IsConstructibleTorsion G) : IsConstructibleTorsion ((shriek j).obj G) := by
  let V : U.affineOpens := ⟨⊤, isAffineOpen_top U⟩
  obtain ⟨S, hS⟩ := hG V
  have : IsIso V.1.ι := by
    change IsIso (⊤ : U.Opens).ι
    rw [← Scheme.topIso_hom]; infer_instance
  let q : U ⟶ V.1.toScheme := inv V.1.ι
  have h := isFiniteLocallyConstant_pullback_stratum q S hS
  have e : (smallEtalePullback q).obj ((smallEtalePullback V.1.ι).obj G) ≅ G :=
    ((smallEtalePullbackComp q V.1.ι).app G).symm ≪≫
      eqToIso (by rw [show q ≫ V.1.ι = 𝟙 U from IsIso.inv_hom_id V.1.ι]) ≪≫
      (smallEtalePullbackId U).app G
  refine isConstructibleTorsion_shriek_of_strat j (S.pullback q) fun i ↦ ?_
  exact (isFiniteLocallyConstant_iso ((smallEtalePullback _).mapIso e)).mp (h i)

end WeilConjectures.TraceFormula.ModEll.PNHc
end

end
