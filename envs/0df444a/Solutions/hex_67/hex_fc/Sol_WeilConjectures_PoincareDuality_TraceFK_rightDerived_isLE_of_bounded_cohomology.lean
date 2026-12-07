-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.rightDerived_isLE_of_bounded_cohomology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:56.032668+00:00
-- url     : https://prove2.me/submissions/c433d7dc-da74-4711-b1c2-ac3cb3852efb

import Mathlib
import Definitions.hex_6a.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeAmplitude

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.rightDerived_isLE_of_bounded_cohomology`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.tA WeilConjectures.PoincareDuality.TraceFK.tB WeilConjectures.PoincareDuality.TraceFK.upper_of_single from Definitions.hex_6a.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeAmplitude

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK
open private tA tB upper_of_single from Definitions.hex_6a.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeAmplitude

open WeilConjectures.TraceFormula.Additivity (rfMapTriangle rfMapTriangle_distinguished)

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] (P : A → Prop) (d : ℤ)

set_option backward.isDefEq.respectTransparency.types false in

/-- Amplitude of derived functors on bounded complexes -/
theorem _root_.solution
    (hP : ∀ {X Y : A}, (X ≅ Y) → P X → P Y)
    (hsingle : ∀ (i : ℤ) (X : A), P X →
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj X)).IsLE (i + d)) :
    ∀ (l : ℕ) (K : DerivedCategory.Plus A) (a : ℤ), K.IsGE a → K.IsLE (a + l) →
      (∀ i, a ≤ i → i ≤ a + l → P ((DerivedCategory.Plus.homologyFunctor A i).obj K)) →
      (F.rightDerivedFunctorPlus.obj K).IsLE (a + l + d) := by
  intro l
  induction l with
  | zero =>
    intro K a hge hle hK
    have : K.IsLE a := by simpa using hle
    simpa using upper_of_single F P d hP hsingle K a (hK a le_rfl (by simp))
  | succ l ih =>
    intro K a hge hle hK
    let t := tA (A := A)
    let T := (t.triangleLEGE a (a + 1) rfl).obj K
    have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished a (a + 1) rfl K
    let U := DerivedCategory.Plus.ι.mapTriangle.obj T
    have hU : U ∈ distTriang _ := DerivedCategory.Plus.ι.map_distinguished T hT
    have h₁ : T.obj₁.IsGE a := by
      change ((t.truncLE a).obj K).IsGE a
      infer_instance
    have h₁' : T.obj₁.IsLE a := by
      change ((t.truncLE a).obj K).IsLE a
      infer_instance
    have h₃ : T.obj₃.IsGE (a + 1) := by
      change ((t.truncGE (a + 1)).obj K).IsGE (a + 1)
      infer_instance
    have h₃' : T.obj₃.IsLE (a + 1 + (l : ℤ)) := by
      have eq : a + 1 + (l : ℤ) = a + ((l + 1 : ℕ) : ℤ) := by omega
      rw [eq]
      change ((t.truncGE (a + 1)).obj K).IsLE _
      infer_instance
    have hz₃ (i : ℤ) (hi : i < a + 1) :
        IsZero ((DerivedCategory.homologyFunctor A i).obj U.obj₃) :=
      by
        change IsZero ((DerivedCategory.homologyFunctor A i).obj
          (DerivedCategory.Plus.ι.obj T.obj₃))
        exact DerivedCategory.isZero_of_isGE (DerivedCategory.Plus.ι.obj T.obj₃) (a + 1) i hi
    have hz₁ (i : ℤ) (hi : a < i) :
        IsZero ((DerivedCategory.homologyFunctor A i).obj U.obj₁) :=
      by
        change IsZero ((DerivedCategory.homologyFunctor A i).obj
          (DerivedCategory.Plus.ι.obj T.obj₁))
        exact DerivedCategory.isZero_of_isLE (DerivedCategory.Plus.ι.obj T.obj₁) a i hi
    have hcoh₁ : P ((DerivedCategory.Plus.homologyFunctor A a).obj T.obj₁) := by
      let u := (DerivedCategory.homologyFunctor A a).map U.mor₁
      have : Mono u := (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff U hU
        (a - 1) a (by omega)).2 ((hz₃ (a - 1) (by omega)).eq_of_src _ _)
      have : Epi u := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff U hU a).2
        ((hz₃ a (by omega)).eq_of_tgt _ _)
      have hu : IsIso u := isIso_of_mono_of_epi u
      exact hP (@asIso _ _ _ _ u hu).symm (hK a le_rfl (by omega))
    have hcoh₃ (i : ℤ) (hi : a + 1 ≤ i) (hi' : i ≤ a + 1 + (l : ℤ)) :
        P ((DerivedCategory.Plus.homologyFunctor A i).obj T.obj₃) := by
      let u := (DerivedCategory.homologyFunctor A i).map U.mor₂
      have : Mono u := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff U hU i).2
        ((hz₁ i (by omega)).eq_of_src _ _)
      have : Epi u := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff U hU i
        (i + 1) rfl).2 ((hz₁ (i + 1) (by omega)).eq_of_tgt _ _)
      have hu : IsIso u := isIso_of_mono_of_epi u
      exact hP (@asIso _ _ _ _ u hu) (hK i (by omega) (by omega))
    have b₁ := upper_of_single F P d hP hsingle T.obj₁ a hcoh₁
    have b₃ := ih T.obj₃ (a + 1) h₃ h₃' hcoh₃
    let V := (rfMapTriangle F).obj T
    have hV : V ∈ distTriang _ := rfMapTriangle_distinguished F T hT
    refine (tB (B := B)).isLE₂ V hV _ ?_ ?_
    · let : (tB (B := B)).IsLE V.obj₁ (a + d) := b₁
      exact (tB (B := B)).isLE_of_le V.obj₁ (a + d) _ (by omega)
    · have eq : a + ((l + 1 : ℕ) : ℤ) + d = a + 1 + (l : ℤ) + d := by omega
      rw [eq]
      exact b₃

end

end WeilConjectures.PoincareDuality.TraceFK
end

end
