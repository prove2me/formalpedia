-- Prove2me | solution 1 for GlobalTheory.HypPair.exists_extend_hom
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T06:05:39.130531+00:00
-- url     : https://prove2.me/submissions/ba7dc1ff-6cbb-4467-bd20-14276313b928

import Mathlib

noncomputable section
open MeasureTheory Matrix ValuativeRel Filter
open scoped Topology

theorem solution {V : Type} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) :
    ∃ x : Module.End ℂ S →* Module.End ℂ V, ∀ T (v : S), x T v = T v := by
  obtain ⟨W, h⟩ := Submodule.exists_isCompl S
  obtain ⟨f, hf⟩ : ∃ f : Module.End ℂ S → Module.End ℂ V,
      f = fun T => LinearMap.ofIsCompl h (S.subtype ∘ₗ T) W.subtype := ⟨_, rfl⟩
  have hl : ∀ T (v : S), f T v = T v := fun T v => by
    rw [hf]; exact LinearMap.ofIsCompl_apply_left h v
  have hr : ∀ T (w : W), f T w = w := fun T w => by
    rw [hf]; exact LinearMap.ofIsCompl_apply_right h w
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, hl⟩
  · have := LinearMap.ofIsCompl_eq h (φ := S.subtype ∘ₗ (1 : Module.End ℂ S)) (ψ := W.subtype)
      (χ := (1 : Module.End ℂ V)) (fun u => rfl) (fun u => rfl)
    rw [hf]; exact this
  · intro T₁ T₂
    have := LinearMap.ofIsCompl_eq h (φ := S.subtype ∘ₗ (T₁ * T₂)) (ψ := W.subtype)
      (χ := f T₁ * f T₂) (fun u => by simp [Module.End.mul_apply, hl]) (fun u => by simp [Module.End.mul_apply, hr])
    rw [hf] at this ⊢; exact this
