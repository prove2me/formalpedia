-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekAb_single_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:29.693406+00:00
-- url     : https://prove2.me/submissions/0bba4e52-1d8c-4b0b-b080-a60407007cf8

import Mathlib
import Definitions.hex_64.hex_92.Def_WeilConjectures_Etale_LerayShriekAbSingleTorsionDefs

attribute [local instance] WeilConjectures.Etale.tcShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekAb_single_torsion`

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
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma tc_tors_iso {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] {A B : 𝒞} (e : A ≅ B) {n : ℕ}
    (h : n • 𝟙 B = 0) : n • 𝟙 A = 0 := by
  have h' : e.hom ≫ (n • 𝟙 B) ≫ e.inv = n • 𝟙 A := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.hom_inv_id]
  rw [← h', h, Limits.zero_comp, Limits.comp_zero]

/-- $\ell$-primary torsion of $R(i,r)_!$ on a sheaf placed in any degree -/
theorem _root_.solution {X P S : Scheme.{0}} (i : X ⟶ P) [IsOpenImmersion i] (r : P ⟶ S)
    (W : SmallEtaleAbelianSheaf X) (ℓ : ℕ)
    (h0 : ∀ c : ℤ, ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ c).obj ((lerayShriekAb i r).obj ((Sp _ 0).obj W))) = 0)
    (a : ℕ) (c : ℤ) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ c).obj ((lerayShriekAb i r).obj ((Sp _ (a : ℤ)).obj W))) = 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ShiftStep (lerayShriekAb i r), IsIso σ :=
    ⟨(ShiftStep.ofCommShift (pullPlus (shriek i))).comp (rfShift (smallEtalePushforward r)),
      ShiftStep.isIso_comp _ _⟩
  induction a generalizing c with
  | zero => simpa using h0 c
  | succ a ih =>
    have e : (lerayShriekAb i r).obj ((Sp _ (a : ℤ)).obj W) ≅
        ((lerayShriekAb i r).obj ((Sp _ ((a + 1 : ℕ) : ℤ)).obj W))⟦(1 : ℤ)⟧ :=
      (lerayShriekAb i r).mapIso (((DerivedCategory.Plus.singleFunctors _).shiftIso 1 (a : ℤ) ((a + 1 : ℕ) : ℤ)
        (by push_cast; ring)).app W).symm ≪≫ asIso (σ.app _)
    have hH : (Hp _ (c - 1)).obj (((lerayShriekAb i r).obj ((Sp _ ((a + 1 : ℕ) : ℤ)).obj W))⟦(1 : ℤ)⟧) ≅
        (Hp _ c).obj ((lerayShriekAb i r).obj ((Sp _ ((a + 1 : ℕ) : ℤ)).obj W)) :=
      ((Hp (SmallEtaleAbelianSheaf S) 0).shiftIso (1 : ℤ) (c - 1) c (by ring)).app _
    obtain ⟨N, hN⟩ := ih (c - 1)
    exact ⟨N, tc_tors_iso (hH.symm ≪≫ ((Hp _ (c - 1)).mapIso e).symm) hN⟩

end WeilConjectures.Etale
end

end
