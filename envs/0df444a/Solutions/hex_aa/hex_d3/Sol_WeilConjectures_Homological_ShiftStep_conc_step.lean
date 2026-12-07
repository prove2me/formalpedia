-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.conc_step
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T04:32:41.722278+00:00
-- url     : https://prove2.me/submissions/2a4fba83-1776-4653-ad3a-eb118a4498b4

import Mathlib
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app
import Theorems.hex_bf.hex_1e.Thm_WeilConjectures_Homological_ShiftStep_conc_core
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.conc_step`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "𝐒" => DerivedCategory.Plus.singleFunctor
local notation "𝐇" => DerivedCategory.Plus.homologyFunctor

namespace WeilConjectures.Homological

namespace ShiftStep

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A'] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]

/-- The composite step on a concentrated image, one step -/
theorem _root_.solution {Λ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus A'}
    {Ψ : DerivedCategory.Plus A' ⥤ DerivedCategory.Plus B} (σΛ : ShiftStep Λ) (σΨ : ShiftStep Ψ) [IsIso σΛ]
    [IsIso σΨ] (N : A) (hB : ∀ i : ℕ, (Λ.obj ((𝐒 A i).obj N)).IsLE (i : ℤ))
    (c : ∀ i : ℕ, Λ.obj ((𝐒 A i).obj N) ⟶ (𝐒 A' i).obj ((𝐇 A' i).obj (Λ.obj ((𝐒 A i).obj N))))
    (hc : ∀ i : ℕ, (𝐇 A' i).map (c i) ≫
      (sH (i : ℤ) : _ ≅ 𝟭 A').hom.app ((𝐇 A' i).obj (Λ.obj ((𝐒 A i).obj N))) = 𝟙 _) (n : ℕ) :
    (Λ ⋙ Ψ).map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
          (by omega)).hom.app N) ≫ Ψ.map (c n ≫ (𝐒 A' n).map ((σΛ.singleRead n 0).hom.app N)) ≫
        Ψ.map (((DerivedCategory.Plus.singleFunctors A').shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).inv.app
          ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N)))) ≫
        σΨ.app ((𝐒 A' ((n : ℤ) + 1)).obj ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N)))) =
      (σΛ.comp σΨ).app ((𝐒 A ((n : ℤ) + 1)).obj N) ≫
        (Ψ.map (c (n + 1) ≫ (𝐒 A' (n + 1)).map ((σΛ.singleRead (n + 1) 0).hom.app N)))⟦(1 : ℤ)⟧' := by
  have R := WeilConjectures.Homological.ShiftStep.conc_core σΛ N hB c hc n
  have R' : Λ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).hom.app N) ≫
      (c n ≫ (𝐒 A' n).map ((σΛ.singleRead n 0).hom.app N)) ≫
      ((DerivedCategory.Plus.singleFunctors A').shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).inv.app
        ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N))) =
      σΛ.app ((𝐒 A ((n : ℤ) + 1)).obj N) ≫
        (c (n + 1) ≫ (𝐒 A' (n + 1)).map ((σΛ.singleRead (n + 1) 0).hom.app N))⟦(1 : ℤ)⟧' := by
    rw [← cancel_mono (((DerivedCategory.Plus.singleFunctors A').shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
      (by omega)).hom.app ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N))))]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact R
  have hσ : Ψ.map ((c (n + 1) ≫ (𝐒 A' (n + 1)).map ((σΛ.singleRead (n + 1) 0).hom.app N))⟦(1 : ℤ)⟧') ≫
      σΨ.app ((𝐒 A' ((n : ℤ) + 1)).obj ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N)))) =
      σΨ.app (Λ.obj ((𝐒 A ((n : ℤ) + 1)).obj N)) ≫
        (Ψ.map (c (n + 1) ≫ (𝐒 A' (n + 1)).map ((σΛ.singleRead (n + 1) 0).hom.app N)))⟦(1 : ℤ)⟧' :=
    σΨ.naturality _
  rw [ShiftStep.comp_app, Category.assoc, ← hσ]
  have R'' := congrArg Ψ.map R'
  simp only [Functor.map_comp] at R''
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  rw [reassoc_of% R'']

end ShiftStep

end WeilConjectures.Homological
end

end
