-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekTopReadNatIso_truncation_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:05.983816+00:00
-- url     : https://prove2.me/submissions/0d5bf72a-1f88-4159-9f8e-ec7d292b93fd

import Mathlib
import Definitions.hex_ed.hex_d2.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoTruncationShiftDefs
import Theorems.hex_5e.hex_4c.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_hom_app
import Theorems.hex_73.hex_ec.Thm_WeilConjectures_Homological_ShiftStep_singleRead_pullPlus
import Theorems.hex_cb.hex_53.Thm_WeilConjectures_Homological_topKappa_exact
import Theorems.hex_85.hex_71.Thm_WeilConjectures_Homological_topReadShiftIso_heq

attribute [local instance] WeilConjectures.Etale.tzqShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekTopReadNatIso_truncation_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective rfShift)

open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso topTruncationNatIso lerayShriekAb lerayShriekTopReadNatIso rightDerivedSingleHomologyNatIso)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Top reading of a diagram bounded by $n$ through the truncation and the shifted reading -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {Y Q S : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsLocallyNoetherian S] [IsProper q] (hq : LocallyProjective K q)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D]
    (F : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf Y)) (n : ℕ)
    [∀ x, (F.obj x).IsLE (n : ℤ)] [∀ x, ((F ⋙ pullPlus (shriek k)).obj x).IsLE (n : ℤ)]
    (ht : ∀ (x : D) (i : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ i).obj (F.obj x)) = 0) (x : D) :
    (lerayShriekTopReadNatIso k q hq d ℓ hd hℓ F n ht).hom.app x =
      (Hp _ ((n : ℤ) + 2 * (d : ℤ))).map ((lerayShriekAb k q).map
          ((DerivedCategory.Plus.TStructure.t.truncGEπ (n : ℤ)).app (F.obj x) ≫
            (topTruncationNatIso F (n : ℤ)).hom.app x)) ≫
        (ShiftStep.singleRead (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k)))
          (rfShift (smallEtalePushforward q))) n (2 * d)).hom.app ((Hp _ (n : ℤ)).obj (F.obj x)) ≫
        (Hp _ ((2 * d : ℕ) : ℤ)).map ((smallEtalePushforward q).rightDerivedFunctorPlus.map
          ((exactPlusSingleNatIso (shriek k) 0).hom.app ((Hp _ (n : ℤ)).obj (F.obj x)))) := by
  rw [lerayShriekTopReadNatIso_hom_app]
  have tk := topKappa_exact (shriek k) F (n : ℤ) x
  have hT : topReadShiftIso (smallEtalePushforward q) n d =
      rightDerivedSingleHomologyNatIso (smallEtalePushforward q) n (2 * d) :=
    eq_of_heq (topReadShiftIso_heq _ n d)
  have hI := ShiftStep.singleRead_pullPlus (shriek k) (smallEtalePushforward q) ((Hp _ (n : ℤ)).obj (F.obj x)) n (2 * d)
  have key : ((DerivedCategory.Plus.TStructure.t.truncGEπ (n : ℤ)).app ((F ⋙ pullPlus (shriek k)).obj x) ≫
        (topTruncationNatIso (F ⋙ pullPlus (shriek k)) (n : ℤ)).hom.app x) ≫
        (Sp _ (n : ℤ)).map ((exactPlusHomologyNatIso (shriek k) (n : ℤ)).hom.app (F.obj x)) =
      (pullPlus (shriek k)).map ((DerivedCategory.Plus.TStructure.t.truncGEπ (n : ℤ)).app (F.obj x) ≫
          (topTruncationNatIso F (n : ℤ)).hom.app x) ≫
        (exactPlusSingleNatIso (shriek k) (n : ℤ)).hom.app ((Hp _ (n : ℤ)).obj (F.obj x)) := by
    rw [← tk]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [key, Functor.map_comp, Functor.map_comp, Category.assoc, hT]
  erw [hI]
  rfl

end WeilConjectures.Etale
end

end
