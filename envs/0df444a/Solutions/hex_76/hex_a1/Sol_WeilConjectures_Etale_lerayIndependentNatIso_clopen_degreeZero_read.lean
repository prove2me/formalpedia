-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_clopen_degreeZero_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T20:07:37.691341+00:00
-- url     : https://prove2.me/submissions/a2b2bda4-fd2a-42f6-9ff4-914674ff7731

import Mathlib
import Definitions.hex_59.hex_32.Def_WeilConjectures_Etale_LerayIndependentNatIsoClopenDegreeZeroReadDefs
import Theorems.hex_89.hex_36.Thm_WeilConjectures_Etale_lerayDominatedNatIso_clopen_degreeZero_read
import Theorems.hex_3e.hex_4c.Thm_WeilConjectures_Etale_lerayDominatedNatIso_id
import Theorems.hex_69.hex_6a.Thm_WeilConjectures_Etale_lerayIndependentNatIso_eq_of_dominating

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.zndShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_clopen_degreeZero_read`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero reading of the change of model from $(1,pj)$ to $(j,p)$ for an open and closed section -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X P S : Scheme.{0}} (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j]
    (p : P ⟶ S) [IsProper p] [LocallyOfFiniteType ((j ≫ p) ≫ w)] [LocallyOfFiniteType (p ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hjp : LocallyProjective K (j ≫ p)) (hp : LocallyProjective K p)
    (h : 𝟙 X ≫ j ≫ p = j ≫ p) (h1 : LocallyProjective K (𝟙 X)) (hj : LocallyProjective K j)
    (H1 : IsPullback (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X)) (H : IsPullback (𝟙 X) (𝟙 X) j j)
    (gT : X ⟶ Spec (.of K)) [LocallyOfFiniteType gT] (ν : ℕ) :
    let Λ := (CurveTr.Dsh ℓ X).obj ν
    (Hp _ ((0 : ℕ) : ℤ)).map ((lerayIndependentNatIso w (𝟙 X) (j ≫ p) j p hjp hp h (constantLevelComplex ℓ X)
        (constantLevelComplex_isLevel ℓ X)).hom.app ν ≫
      (derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward p) 0).hom.app ((shriek j).obj Λ) ≫
      (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app ((shriek j).obj Λ) =
    (Hp _ ((0 : ℕ) : ℤ)).map ((derivedPush (j ≫ p)).map ((exactPlusSingleNatIso (shriek (𝟙 X)) 0).hom.app Λ)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward (j ≫ p)) 0).hom.app ((shriek (𝟙 X)).obj Λ) ≫
      (smallEtalePushforward (j ≫ p)).rightDerivedZeroIsoSelf.hom.app ((shriek (𝟙 X)).obj Λ) ≫
      ((smallEtalePushforward (j ≫ p)).map ((shriekIdIso X).hom.app Λ) ≫
        (smallEtalePushforwardComp j p).inv.app Λ ≫
        (smallEtalePushforward p).map ((ShriekFin.clopenIso j).inv.app Λ)) := by
  intro Λ
  rw [lerayIndependentNatIso_eq_of_dominating w (𝟙 X) (j ≫ p) j p hjp hp h (𝟙 X) (𝟙 X) j h1 hj h H1 H gT,
    lerayDominatedNatIso_id (𝟙 X) (j ≫ p) h1 H1]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.inv, eqToIso.hom,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact lerayDominatedNatIso_clopen_degreeZero_read ℓ j hj p H ν

end WeilConjectures.Etale
end

end
