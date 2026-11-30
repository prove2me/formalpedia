-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.iSupIndep_eigSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:54:40.539049+00:00
-- url     : https://prove2.me/submissions/67c27582-19fc-46e8-a6c3-9c230e030d72

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
import Definitions.hex_f7.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternal
import Theorems.hex_a4.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_exists_integral_generator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open Polynomial NumberField
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution {Ω E F I : Type} [Field Ω] [CharZero Ω] [AddCommGroup E] [Module Ω E] [Field F] [NumberField F]
    (ρ : 𝓞 F →+* Module.End Ω E) (σ : I → (𝓞 F →+* Ω)) (hσ : Function.Injective σ) :
    iSupIndep fun s => eigSp ρ (σ s) := by
  obtain ⟨θ, -, -, -, -, hgen⟩ := Cusp.exists_integral_generator F
  have hagree : ∀ (τ : 𝓞 F →+* Ω) (P : ℤ[X]), τ (aeval θ P) = aeval (τ θ) P := fun τ P =>
    (aeval_algHom_apply τ.toIntAlgHom θ P).symm
  have hinj : Function.Injective fun s => σ s θ := by
    intro s t hst
    apply hσ
    ext a
    obtain ⟨n, P, hn, hP⟩ := hgen a
    have h1 := hagree (σ s) P
    have h2 := hagree (σ t) P
    have hst' : σ s θ = σ t θ := hst
    rw [hst', ← h2, ← hP, map_mul, map_mul, map_intCast, map_intCast] at h1
    exact mul_left_cancel₀ (by exact_mod_cast hn) h1
  refine ((Module.End.eigenspaces_iSupIndep (ρ θ)).comp hinj).mono fun s x hx => ?_
  have hx' := (Submodule.mem_iInf _).1 hx θ
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hx'
  exact Module.End.mem_eigenspace_iff.2 hx'
end GlobalTheory.CompanionTheory.Ar
