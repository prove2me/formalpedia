-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.PNHc.pnHcCompareHyp_of_geom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:02:15.292344+00:00
-- url     : https://prove2.me/submissions/8e4ccf95-2bdc-4f54-ac23-a6dc9997d08a

import Mathlib
import Definitions.hex_17.hex_5d.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy2
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_be.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_isConstructibleTorsion_shriek_of_isAffine_prime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.PNHc.pnHcCompareHyp_of_geom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll WeilConjectures.TraceFormula.Additivity WeilConjectures.CurveTrace WeilConjectures.TraceFormula.ModEll.PNCd

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

section Compare

variable (Ω : Type)
  [Field Ω]
  [IsAlgClosed Ω]
  {X X' V T : Scheme.{0}}
  (p : X' ⟶ X)
  (hp : LocallyProjective Ω p)
  (k : T ⟶ X)
  [IsClosedImmersion k]
  (a : V ⟶ X')
  [IsOpenImmersion a]
  (b : V ⟶ (openCompl k).toScheme)
  [IsIso b]

end Compare

variable (ℓ : ℕ)

/-- The hyperplane comparison follows from its geometric input -/
theorem _root_.solution (hg : PNGeomHyp) : PNHcCompareHyp ℓ := by
  intro Ω _ _ hℓ n
  obtain ⟨ι, hι, hU, Z, κ, hκ, e, X', p, q, s, hp, hq, h₁, h₂⟩ := hg Ω n
  let u := e.hom ≫ jCompl κ
  refine ⟨ι, hι, u, inferInstance, fun G hG hℓG ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · exact WeilConjectures.TraceFormula.ModEll.PNHc.isConstructibleTorsion_shriek_of_isAffine_prime u
      ((isConstructibleTorsion_iso ((restrIsoPullback (jCompl ι)).app G)).mpr
        (isConstructibleTorsion_pullback _ hG))
  · have hℓ0 : 0 < ℓ := Nat.pos_of_ne_zero (fun h ↦ hℓ (by rw [h, Nat.cast_zero]))
    let F := (restr (jCompl ι)).obj G
    have hF : ℓ • 𝟙 F = 0 := nsmul_id_map (restr (jCompl ι)) hℓG
    have : IsOpenImmersion s := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      h₁.flip inferInstance
    obtain ⟨c₁⟩ := H_shriek_equiv_of_isPullback Ω p hp ι s (𝟙 _) h₁ F hℓ0 hF i
    obtain ⟨c₂⟩ := H_shriek_equiv_of_isPullback Ω q hq κ s e.hom h₂ F hℓ0 hF i
    let d₁ : (shriek (jCompl ι)).obj ((smallEtalePushforward (𝟙 _)).obj F) ≅
        (shriek (jCompl ι)).obj F :=
      (shriek (jCompl ι)).mapIso ((smallEtalePushforwardId _).app F)
    let d₂ : (shriek (jCompl κ)).obj ((smallEtalePushforward e.hom).obj F) ≅ (shriek u).obj F :=
      (shriek (jCompl κ)).mapIso ((pushforwardIsoShriek e).app F) ≪≫
        ((shriekCompIso e.hom (jCompl κ)).app F).symm
    exact ⟨((HIsoEquiv d₁ i).symm.trans c₁.symm).trans (c₂.trans (HIsoEquiv d₂ i))⟩

end WeilConjectures.TraceFormula.ModEll.PNHc
end

end
