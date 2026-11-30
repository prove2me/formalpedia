-- Prove2me | solution 1 for GlobalTheory.ChangeRing.mapExactFunctor_natTrans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:07:28.978011+00:00
-- url     : https://prove2.me/submissions/5f587168-00d1-4a54-801f-c027bad3fc62

import Mathlib
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite Abelian
open GlobalTheory GlobalTheory.ChangeRing
universe w w' w'' v₁ v₂ v₃ u₁ u₂ u₃
variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w'} B]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w''} D]
attribute [local instance] Ext.subsingleton_of_injective
variable (Φ : A ⥤ B) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
namespace GlobalTheory.ChangeRing
theorem _root_.solution (Ψ : A ⥤ B) [Ψ.Additive] [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
    (τ : Φ ⟶ Ψ) (n : ℕ) {Z F : A} (x : Ext.{w} Z F n) :
    (x.mapExactFunctor.{w, w'} Φ).comp (Ext.mk₀ (τ.app F)) (add_zero n) =
      (Ext.mk₀ (τ.app Z)).comp (x.mapExactFunctor.{w, w'} Ψ) (zero_add n) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective Z F).surjective x
    simp [Ext.mapExactFunctor_mk₀]
  | succ n hn =>
    obtain ⟨I, Q, i, q, h, hS, -, hx⟩ := exists_shift.{w} (Z := Z) F n
    obtain ⟨y, rfl⟩ := hx x
    obtain ⟨e, he, hnat⟩ : ∃ e : Ext.{w} Q F 1, y.comp hS.extClass rfl = y.comp e rfl ∧
        (e.mapExactFunctor.{w, w'} Φ).comp (Ext.mk₀ (τ.app F)) (add_zero 1) =
          (Ext.mk₀ (τ.app Q)).comp (e.mapExactFunctor.{w, w'} Ψ) (zero_add 1) := by
      refine ⟨hS.extClass, rfl, ?_⟩
      have h1 := (hS.map_of_exact Φ).extClass_naturality (hS.map_of_exact Ψ)
        ((ShortComplex.mk i q h).mapNatTrans τ)
      rw [← Ext.mapExactFunctor_extClass, ← Ext.mapExactFunctor_extClass] at h1
      exact h1
    rw [he, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero, hnat,
      ← Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega), ← hn y, Ext.comp_assoc_of_second_deg_zero]
end GlobalTheory.ChangeRing
