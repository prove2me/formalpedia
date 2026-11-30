-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lines.Lift.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:35:21.24917+00:00
-- url     : https://prove2.me/submissions/8cb766d7-7cfd-4ff1-a676-0c6959b864f2

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_6a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinates
import Theorems.hex_6e.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Lines_Lift_coord_one_tmul
import Theorems.hex_02.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Lines_Lift_coord_smul
import Theorems.hex_e3.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Lines_Lift_one_tmul_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines GlobalTheory.CompanionTheory.Ar.Lines.Lift
open ComplexAt
noncomputable section
variable {L : Type} [Field L] [NumberField L] {K : Type} [Field K] [NumberField K] [Algebra L K]
  {E : Type} [AddCommGroup E] [Module (𝓞 L) E]
namespace GlobalTheory.CompanionTheory.Ar.Lines.Lift
theorem _root_.solution (F : Submodule (𝓞 L) E) {i : ℕ} (f : Fin i → F) (c : F →ₗ[𝓞 L] (Fin i → L))
    (hc : ∀ x, ∃ (D : 𝓞 L) (a : Fin i → 𝓞 L), D ≠ 0 ∧ D • x = ∑ j, a j • f j ∧
      ∀ j, (D : L) * c x j = a j)
    (x : Fin i → K)
    (hx : x ∈ Submodule.span (𝓞 K) ((fun (w : Fin i → L) j => algebraMap L K (w j)) ''
      (LinearMap.range c : Submodule (𝓞 L) (Fin i → L)))) :
    ∃ X : 𝓞 K ⊗[𝓞 L] E, ∀ τ : K →+* ℂ,
      baseChangeCoord τ ((1 : ComplexAt τ) ⊗ₜ[𝓞 K] X) =
        ∑ j, τ (x j) • ((1 : ComplexAt (τ.comp (algebraMap L K))) ⊗ₜ[𝓞 L] (f j : E)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, ⟨y, rfl⟩, rfl⟩ := hx
    obtain ⟨D, a, hD, hDy, ha⟩ := hc y
    refine ⟨(1 : 𝓞 K) ⊗ₜ[𝓞 L] (y : E), fun τ => ?_⟩
    rw [coord_one_tmul]
    have hD' : ((D : 𝓞 L) : L) ≠ 0 := by exact_mod_cast hD
    have hσ : (τ.comp (algebraMap L K)) (D : L) ≠ 0 := (map_ne_zero _).2 hD'
    have h1 : D • (y : E) = ∑ j, a j • (f j : E) := by
      have := congrArg Subtype.val hDy
      simpa using this
    have H : (τ.comp (algebraMap L K)) (D : L) •
        ((1 : ComplexAt (τ.comp (algebraMap L K))) ⊗ₜ[𝓞 L] (y : E)) =
        (τ.comp (algebraMap L K)) (D : L) •
          ∑ j, τ (algebraMap L K (c y j)) •
            ((1 : ComplexAt (τ.comp (algebraMap L K))) ⊗ₜ[𝓞 L] (f j : E)) := by
      rw [← one_tmul_smul, h1, tmul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_tmul_smul, smul_smul, ← ha j, map_mul]
      rfl
    have H2 := congrArg (fun v => ((τ.comp (algebraMap L K)) (D : L))⁻¹ • v) H
    simp only [inv_smul_smul₀ hσ] at H2
    simpa using H2
  | zero => exact ⟨0, fun τ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨X, hX⟩ := hx
    obtain ⟨Y, hY⟩ := hy
    refine ⟨X + Y, fun τ => ?_⟩
    rw [tmul_add, map_add, hX, hY, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, map_add, add_smul]
  | smul b x _ hx =>
    obtain ⟨X, hX⟩ := hx
    refine ⟨b • X, fun τ => ?_⟩
    rw [coord_smul, hX, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, Pi.smul_apply, Algebra.smul_def, map_mul]
end GlobalTheory.CompanionTheory.Ar.Lines.Lift
