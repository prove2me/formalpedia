-- Prove2me | solution 1 for WeilConjectures.Etale.openCounit_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T12:01:00.075819+00:00
-- url     : https://prove2.me/submissions/872dd552-76ce-4984-829e-b2fc643ef499

import Mathlib
import Definitions.hex_36.hex_31.Def_WeilConjectures_Etale_OpenExchangeDegreeZeroCoreDiagramDefs
import Theorems.hex_bc.hex_7d.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_iota
import Theorems.hex_67.hex_12.Thm_WeilConjectures_Etale_counit_single

attribute [local instance] WeilConjectures.Etale.gsqShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openCounit_single`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Homological (exactPlusSingleNatIso_hom_iota)
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Abstrait

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

end Abstrait

set_option backward.isDefEq.respectTransparency.types false in
/-- The counit of $k_!\dashv k^*$ on a sheaf placed in degree zero -/
theorem _root_.solution {Y Q : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] (Z : SmallEtaleAbelianSheaf Q) :
    (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).counit.app ((Sp _ 0).obj Z) =
      (pullPlus (shriek k)).map ((exactPlusSingleNatIso (restr k) 0).hom.app Z) ≫
        (exactPlusSingleNatIso (shriek k) 0).hom.app ((restr k).obj Z) ≫
        (Sp _ 0).map ((shriekAdj k).counit.app Z) := by
  apply DerivedCategory.Plus.ι.map_injective
  have hε : DerivedCategory.Plus.ι.map
      ((WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).counit.app ((Sp _ 0).obj Z)) =
      (exactDerivedAdjunction (shriekAdj k)).counit.app (DerivedCategory.Plus.ι.obj ((Sp _ 0).obj Z)) := by
    unfold WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
    rw [Adjunction.map_restrictFullyFaithful_counit_app]
    change 𝟙 _ ≫ (shriek k).mapDerivedCategory.map (𝟙 _) ≫
      (exactDerivedAdjunction (shriekAdj k)).counit.app _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  have hp : DerivedCategory.Plus.ι.map ((pullPlus (shriek k)).map
      ((exactPlusSingleNatIso (restr k) 0).hom.app Z)) =
      (shriek k).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((exactPlusSingleNatIso (restr k) 0).hom.app Z)) := rfl
  rw [Functor.map_comp, Functor.map_comp, hε, hp, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota]
  exact WeilConjectures.Etale.counit_single (shriekAdj k) 0 Z

end WeilConjectures.Etale
end

end
