-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.det_mul_complexConj_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:53:54.751706+00:00
-- url     : https://prove2.me/submissions/b9a282f0-35dd-4f3c-ad35-781507b26a5a

import Mathlib
import Definitions.hex_12.hex_60.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetMulMapDetEqOneOfSesq
import Theorems.hex_eb.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Flat_det_mul_map_det_eq_one_of_sesq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (V : Type) [AddCommGroup V] [Module E V] [Module ℚ V] [IsScalarTower ℚ E V] [FiniteDimensional E V] (B : LinearMap.BilinForm ℚ V), (∀ x, (∀ y, B x y = 0) → x = 0) → (∀ (a : E) x y, B (a • x) y = B x (IsCMField.complexConj E a • y)) → ∀ g : V →ₗ[E] V, (∀ x y, B (g x) (g y) = B x y) → LinearMap.det g * IsCMField.complexConj E (LinearMap.det g) = 1 := by
  intro E _ _ _ V _ _ _ _ _ B hB hc g hg
  have hnd := traceForm_nondegenerate ℚ E
  have hext : ∀ u v : E, (∀ a, Algebra.trace ℚ E (u * a) = Algebra.trace ℚ E (v * a)) → u = v := by
    intro u v huv
    apply ((Algebra.traceForm ℚ E).toDual hnd).injective
    ext a
    simpa [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply] using huv a
  have hex : ∀ x y : V, ∃ u : E, ∀ a, Algebra.trace ℚ E (u * a) = B (a • x) y := by
    intro x y
    obtain ⟨u, hu⟩ := ((Algebra.traceForm ℚ E).toDual hnd).surjective
      ((LinearMap.flip B y) ∘ₗ (LinearMap.toSpanSingleton E V x).restrictScalars ℚ)
    refine ⟨u, fun a => ?_⟩
    have := LinearMap.congr_fun hu a
    simpa [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply] using this
  choose h hh using hex
  let σ : E →+* E := (IsCMField.complexConj E : E →+* E)
  have hσ : ∀ a, σ a = IsCMField.complexConj E a := fun _ => rfl
  let H : V →ₗ[E] V →ₛₗ[σ] E := LinearMap.mk₂'ₛₗ (RingHom.id E) σ h
    (fun x x' y => hext _ _ fun a => by
      rw [add_mul, map_add, hh, hh, hh, smul_add, map_add, LinearMap.add_apply])
    (fun c x y => hext _ _ fun a => by
      rw [RingHom.id_apply, smul_eq_mul, mul_comm c, mul_assoc, hh, hh, smul_smul, mul_comm])
    (fun x y y' => hext _ _ fun a => by
      rw [add_mul, map_add, hh, hh, hh, map_add])
    (fun c x y => hext _ _ fun a => by
      rw [smul_eq_mul, mul_comm (σ c), mul_assoc, hh, hh, mul_smul, hc (σ c), hσ,
        IsCMField.complexConj_apply_apply])
  have hH : ∀ x y, H x y = h x y := fun _ _ => rfl
  refine det_mul_map_det_eq_one_of_sesq σ H (fun x hx => hB x fun y => ?_) g (fun x y => ?_)
  · have := hh x y 1
    rw [← hH, hx, zero_mul, map_zero, one_smul] at this
    exact this.symm
  · rw [hH, hH]
    refine hext _ _ fun a => ?_
    rw [hh, hh, ← map_smul, hg]
end GlobalTheory.CompanionTheory.Ar.Flat
