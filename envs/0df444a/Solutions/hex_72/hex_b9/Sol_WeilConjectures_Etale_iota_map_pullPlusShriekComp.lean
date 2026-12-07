-- Prove2me | solution 1 for WeilConjectures.Etale.iota_map_pullPlusShriekComp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:17.217331+00:00
-- url     : https://prove2.me/submissions/1f5d7a7f-9161-40b0-8a92-3474016d916c

import Mathlib
import Definitions.hex_3a.hex_7d.Def_WeilConjectures_Etale_PullPlusShriekCompIdLeftDefs

attribute [local instance] WeilConjectures.Etale.sq1dShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.iota_map_pullPlusShriekComp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

section Lecture

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end Lecture

/-- The composition isomorphism of extensions by zero on $D^+$ and on $D$ -/
theorem _root_.solution {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (k : P ⟶ Y) [IsOpenImmersion k] (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    DerivedCategory.Plus.ι.map ((pPSC j k).hom.app M) =
      (derivedNatIso (shriekCompIso j k)).hom.app (DerivedCategory.Plus.ι.obj M) ≫
        (derivedCompIso (shriek j) (shriek k)).inv.app (DerivedCategory.Plus.ι.obj M) := by
  have := congr_app (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
    (X := pullPlus (shriek (j ≫ k))) (Y := pullPlus (shriek j) ⋙ pullPlus (shriek k))
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
      (derivedNatIso (shriekCompIso j k) ≪≫ (derivedCompIso (shriek j) (shriek k)).symm)).hom) M
  exact this

end WeilConjectures.Etale
end

end
