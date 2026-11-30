-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.Inhab.isSplit_gaussChars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:52:47.019545+00:00
-- url     : https://prove2.me/submissions/a67e2639-3fef-409a-85d2-3ae0b467d1b3

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
attribute [local instance] GlobalTheory.CompanionTheory.Ar.Crv.Inhab.factPrimeFive
namespace GlobalTheory.CompanionTheory.Ar.Crv.Inhab
theorem _root_.solution : IsSplit gaussChars := by
  have hgen : ∀ x : TensorProduct ℤ (ZMod 5) GaussianInt, ∃ a b : ZMod 5,
      x = a ⊗ₜ (1 : GaussianInt) + b ⊗ₜ (⟨0, 1⟩ : GaussianInt) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul c z =>
      refine ⟨z.re • c, z.im • c, ?_⟩
      rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
      congr 1
      ext <;> simp
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨a', b', rfl⟩ := hy
      exact ⟨a + a', b + b', by simp only [TensorProduct.add_tmul]; abel⟩
  have h0 : gaussChars false ⟨0, 1⟩ = 2 := by
    simp [gaussChars, gaussChar, Zsqrtd.lift_apply_apply]
  have h1 : gaussChars true ⟨0, 1⟩ = -2 := by
    simp [gaussChars, gaussChar, Zsqrtd.lift_apply_apply, starRingEnd_apply]
  unfold IsSplit
  set F := Algebra.TensorProduct.lift (Algebra.ofId (ZMod 5) (Bool → ZMod 5))
    (Pi.algHom ℤ (fun _ : Bool => ZMod 5) fun s => (gaussChars s).toIntAlgHom)
    (fun _ _ => Commute.all _ _) with hF
  have hv : ∀ (a b : ZMod 5) (s : Bool),
      F (a ⊗ₜ (1 : GaussianInt) + b ⊗ₜ (⟨0, 1⟩ : GaussianInt)) s
        = a + b * gaussChars s ⟨0, 1⟩ := by
    intro a b s
    simp [hF, Algebra.ofId_apply]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, b, rfl⟩ := hgen x
    have e0 := congrFun hx false
    have e1 := congrFun hx true
    rw [hv, h0] at e0
    rw [hv, h1] at e1
    have key : ∀ a b : ZMod 5, a + b * 2 = 0 → a + b * -2 = 0 → a = 0 ∧ b = 0 := by decide
    obtain ⟨rfl, rfl⟩ := key a b e0 e1
    simp
  · intro y
    have key : ∀ u w : ZMod 5, ∃ a b : ZMod 5, a + b * 2 = u ∧ a + b * -2 = w := by decide
    obtain ⟨a, b, ha, hb⟩ := key (y false) (y true)
    refine ⟨a ⊗ₜ (1 : GaussianInt) + b ⊗ₜ (⟨0, 1⟩ : GaussianInt), funext fun s => ?_⟩
    rw [hv]
    cases s
    · rw [h0, ha]
    · rw [h1, hb]
end GlobalTheory.CompanionTheory.Ar.Crv.Inhab
