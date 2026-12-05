-- Prove2me | solution 1 for WeilConjectures.Etale.shriekPreservesFLC_split
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:35:32.373626+00:00
-- url     : https://prove2.me/submissions/80a6b06b-f105-4720-8d4b-96d9365bf43a

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_52.hex_70.Def_WeilConjectures_Etale_ShriekStrataFiniteLocallyConstant
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_59.hex_90.Def_WeilConjectures_Etale_SplitCoversHeavy
import Theorems.hex_77.hex_74.Thm_WeilConjectures_Etale_SplitCover_isIso_of_restr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekPreservesFLC_split`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open scoped ZeroObject

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Biproduct

variable {C D : Type*}
  [Category* C]
  [Category* D]
  [Preadditive C]
  [Preadditive D]
  [HasFiniteBiproducts C]
  (G : C ⥤ D)
  [G.Additive]

end Biproduct

section Split

variable {X Y : Scheme.{u}}

variable {π : Y ⟶ X}

/-- Extension by zero along a split étale cover preserves finite local constancy -/
theorem _root_.solution [Etale π] (S : SplitCover π) : ShriekPreservesFLC π := by
  intro H hH
  let g : Fin S.n → SmallEtaleAbelianSheaf Y :=
    fun k ↦ (shriek (S.σ k)).obj ((restr (S.σ k)).obj H)
  let e₁ : ⨁ g ≅ H := @asIso _ _ _ _ (biproduct.desc fun k ↦ (shriekAdj (S.σ k)).counit.app H)
    (S.isIso_shriekDecomp H)
  let e₂ : (shriek π).obj H ≅ ⨁ fun k ↦ (shriek π).obj (g k) :=
    (shriek π).mapIso e₁.symm ≪≫ (shriek π).mapBiproduct g
  refine (isFiniteLocallyConstant_iso e₂).mpr (isFiniteLocallyConstant_biproduct _ fun k ↦ ?_)
  refine (isFiniteLocallyConstant_iso ((shriekCompIso (S.σ k) π).app _)).mp ?_
  exact isFiniteLocallyConstant_shriek_of_eq_id _ (S.σ_π k)
    (isFiniteLocallyConstant_restr (S.σ k) hH)

end Split

end WeilConjectures.Etale
end

end
