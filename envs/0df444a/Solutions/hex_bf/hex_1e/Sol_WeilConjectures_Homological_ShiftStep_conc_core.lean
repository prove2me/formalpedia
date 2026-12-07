-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.conc_core
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T04:31:31.96918+00:00
-- url     : https://prove2.me/submissions/dd3cb0cc-f001-4189-bb0d-33720d2fa08a

import Mathlib
import Theorems.hex_36.hex_ac.Thm_WeilConjectures_Homological_ShiftStep_singleRead_succ_heq
import Theorems.hex_a4.hex_51.Thm_WeilConjectures_Homological_ShiftStep_singleStep_hom_app
import Theorems.hex_0d.hex_60.Thm_WeilConjectures_Homological_homology_injective_isLE
import Theorems.hex_bd.hex_e0.Thm_WeilConjectures_Homological_singleHomology_shift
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
# Solution of `WeilConjectures.Homological.ShiftStep.conc_core`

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

omit [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B] [Abelian A] [Abelian A'] [Abelian B] in
private lemma conc_chain {E : Type*} [Category* E] {X₀ M₁ S₁ W' Y₁ Y₂ Y₃ Y₄ P₁ P₂ M₂ : E}
    (a : X₀ ⟶ M₁) (b : M₁ ⟶ S₁) (s : S₁ ⟶ Y₁) (t : Y₁ ⟶ W') (u : S₁ ⟶ M₁) (r : M₁ ⟶ W')
    (x : X₀ ⟶ Y₂) (y : Y₂ ⟶ Y₃) (z : Y₃ ⟶ Y₄) (e : Y₄ ⟶ Y₁) (p : Y₄ ⟶ P₁) (q : P₁ ⟶ W')
    (p1 : Y₃ ⟶ P₂) (z' : P₂ ⟶ P₁) (p2 : Y₂ ⟶ M₂) (y' : M₂ ⟶ P₂) (u' : P₂ ⟶ M₂) (r' : M₂ ⟶ W')
    (L1 : s ≫ t = u ≫ r) (L2 : b ≫ u = 𝟙 _) (L3 : e ≫ t = p ≫ q) (L4a : z ≫ p = p1 ≫ z')
    (L4b : y ≫ p1 = p2 ≫ y') (L5 : z' ≫ q = u' ≫ r') (L6 : y' ≫ u' = 𝟙 _) (hr : a ≫ r = x ≫ p2 ≫ r') :
    a ≫ b ≫ s ≫ t = x ≫ y ≫ z ≫ e ≫ t := by
  rw [L1, reassoc_of% L2, L3, reassoc_of% L4a, reassoc_of% L4b, L5, reassoc_of% L6, hr]

/-- Shifted reading of a composite step on a concentrated image -/
theorem _root_.solution {Λ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus A'} (σΛ : ShiftStep Λ) [IsIso σΛ]
    (N : A) (hB : ∀ i : ℕ, (Λ.obj ((𝐒 A i).obj N)).IsLE (i : ℤ))
    (c : ∀ i : ℕ, Λ.obj ((𝐒 A i).obj N) ⟶ (𝐒 A' i).obj ((𝐇 A' i).obj (Λ.obj ((𝐒 A i).obj N))))
    (hc : ∀ i : ℕ, (𝐇 A' i).map (c i) ≫
      (sH (i : ℤ) : _ ≅ 𝟭 A').hom.app ((𝐇 A' i).obj (Λ.obj ((𝐒 A i).obj N))) = 𝟙 _) (n : ℕ) :
    Λ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).hom.app N) ≫
        c n ≫ (𝐒 A' n).map ((σΛ.singleRead n 0).hom.app N) =
      σΛ.app ((𝐒 A ((n : ℤ) + 1)).obj N) ≫
        (c (n + 1) ≫ (𝐒 A' (n + 1)).map ((σΛ.singleRead (n + 1) 0).hom.app N))⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.Plus.singleFunctors A').shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).hom.app
          ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N))) := by
  have : (Λ.obj (((DerivedCategory.Plus.singleFunctors A).functor ((n : ℤ) + 1) ⋙
      shiftFunctor (DerivedCategory.Plus A) (1 : ℤ)).obj N)).IsLE (n : ℤ) := by
    have := hB n
    exact DerivedCategory.Plus.TStructure.t.isLE_of_iso
      (Λ.mapIso (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).app N)).symm
      (n : ℤ)
  apply homology_injective_isLE (n : ℤ)
  rw [← cancel_mono ((sH (n : ℤ) : _ ≅ 𝟭 A').hom.app _)]
  simp only [Functor.map_comp, Category.assoc]
  have L1 := (sH (n : ℤ) : _ ≅ 𝟭 A').hom.naturality ((σΛ.singleRead n 0).hom.app N)
  have L2 := hc n
  have L3 := singleHomology_shift (A := A') (n : ℤ) ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N)))
  have L4a := ((𝐇 A' 0).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).hom.naturality
    ((𝐒 A' ((n : ℤ) + 1)).map ((σΛ.singleRead (n + 1) 0).hom.app N))
  have L4b := ((𝐇 A' 0).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).hom.naturality (c (n + 1))
  have L5 := (sH ((n : ℤ) + 1) : _ ≅ 𝟭 A').hom.naturality ((σΛ.singleRead (n + 1) 0).hom.app N)
  have L6 := hc (n + 1)
  have hr1 : (σΛ.singleRead (n + 1) 0).hom.app N =
      (σΛ.singleStep (n : ℤ) ((n : ℤ) + ((0 : ℕ) : ℤ))).inv.app N ≫ (σΛ.singleRead n 0).hom.app N := by
    rw [eq_of_heq (singleRead_succ_heq σΛ n 0)]
    rfl
  have hss : (𝐇 A' n).map (σΛ.app ((𝐒 A ((n : ℤ) + 1)).obj N)) ≫
      ((𝐇 A' 0).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).hom.app (Λ.obj ((𝐒 A ((n : ℤ) + 1)).obj N)) =
      (𝐇 A' n).map (Λ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
        (by omega)).hom.app N)) ≫ (σΛ.singleStep (n : ℤ) ((n : ℤ) + ((0 : ℕ) : ℤ))).hom.app N := by
    rw [singleStep_hom_app]
    erw [← Functor.map_comp_assoc, ← Λ.map_comp, Iso.hom_inv_id_app, Λ.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hr : (𝐇 A' n).map (Λ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
        (by omega)).hom.app N)) ≫ (σΛ.singleRead n 0).hom.app N =
      (𝐇 A' n).map (σΛ.app ((𝐒 A ((n : ℤ) + 1)).obj N)) ≫
        ((𝐇 A' 0).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).hom.app (Λ.obj ((𝐒 A ((n : ℤ) + 1)).obj N)) ≫
        (σΛ.singleRead (n + 1) 0).hom.app N := by
    rw [hr1, reassoc_of% hss, Iso.hom_inv_id_app_assoc]
  exact conc_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L1 L2 L3 L4a L4b L5 L6 hr

end ShiftStep

end WeilConjectures.Homological
end

end
