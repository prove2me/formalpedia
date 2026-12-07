-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.singleRead_comp_concentrated
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:23.166188+00:00
-- url     : https://prove2.me/submissions/344198bf-e539-4a46-908b-3c7a93fc0e4c

import Mathlib
import Definitions.hex_1c.hex_15.Def_WeilConjectures_Homological_ShiftStep_IsIsoRfShift
import Theorems.hex_74.hex_4f.Thm_WeilConjectures_Homological_ShiftStep_singleRead_comm2
import Theorems.hex_0b.hex_74.Thm_WeilConjectures_Homological_ShiftStep_singleRead_zero_heq
import Theorems.hex_aa.hex_d3.Thm_WeilConjectures_Homological_ShiftStep_conc_step

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.singleRead_comp_concentrated`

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

/-- Reading of a composite step through a concentrated intermediate image -/
theorem _root_.solution {Λ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus A'}
    {Ψ : DerivedCategory.Plus A' ⥤ DerivedCategory.Plus B} (σΛ : ShiftStep Λ) (σΨ : ShiftStep Ψ) [IsIso σΛ]
    [IsIso σΨ] (N : A)
    (hB : ∀ i : ℕ, (Λ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N)).IsLE (i : ℤ))
    (c : ∀ i : ℕ, Λ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N) ⟶
      (DerivedCategory.Plus.singleFunctor A' i).obj
        ((DerivedCategory.Plus.homologyFunctor A' i).obj (Λ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N))))
    (hc : ∀ i : ℕ, (DerivedCategory.Plus.homologyFunctor A' i).map (c i) ≫
      (sH (i : ℤ) : _ ≅ 𝟭 A').hom.app
        ((DerivedCategory.Plus.homologyFunctor A' i).obj (Λ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N))) =
      𝟙 _)
    (n m : ℕ) :
    (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ))).map (Ψ.map (c n)) ≫
        (σΨ.singleRead n m).hom.app
          ((DerivedCategory.Plus.homologyFunctor A' n).obj (Λ.obj ((DerivedCategory.Plus.singleFunctor A n).obj N))) ≫
        (DerivedCategory.Plus.homologyFunctor B (m : ℤ)).map
          (Ψ.map ((DerivedCategory.Plus.singleFunctor A' 0).map ((σΛ.singleRead n 0).hom.app N))) =
      ((σΛ.comp σΨ).singleRead n m).hom.app N ≫
        (DerivedCategory.Plus.homologyFunctor B (m : ℤ)).map (Ψ.map (c 0)) := by
  have comm := WeilConjectures.Homological.ShiftStep.singleRead_comm2 (σΛ.comp σΨ) σΨ N ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N)))
    (fun k => Ψ.map (c k ≫ (𝐒 A' k).map ((σΛ.singleRead k 0).hom.app N)))
    (fun k => WeilConjectures.Homological.ShiftStep.conc_step σΛ σΨ N hB c hc k) n m
  have r0 : (σΛ.singleRead 0 0).hom.app N = 𝟙 _ := by
    rw [eq_of_heq (singleRead_zero_heq σΛ 0)]
    rfl
  simp only [Functor.map_comp, Category.assoc] at comm
  rw [r0] at comm
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id] at comm
  have nat := (σΨ.singleRead n m).hom.naturality ((σΛ.singleRead n 0).hom.app N)
  erw [← nat]
  exact comm

end ShiftStep

end WeilConjectures.Homological
end

end
