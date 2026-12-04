-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integral_mul_matrixCoeff_of_isSatakeParameter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:23:34.293155+00:00
-- url     : https://prove2.me/submissions/a4677654-1bee-4602-82ef-5ad5845e63ba

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {μ : Measure (GL (Fin n) F)}
    [μ.IsHaarMeasure] {z : Fin n → ℂˣ} (hz : IsSatakeParameter π μ z) {v₀ : V}
    (hv₀ : v₀ ∈ fixedVectors π (integralGL F n)) (ℓ₀ : Module.Dual ℂ V)
    (h : SphericalHecke μ (F := F) (n := n)) :
    ∫ g, (h : HeckeAlgebra μ) g * matrixCoeff π v₀ ℓ₀ g ∂μ =
      evalAt z (satakeTransform μ h) * ℓ₀ v₀ := by
  have hs : v₀ ∈ smoothVectors π :=
    mem_smoothVectors_of_mem_fixedVectors (isOpen_integralGL F n) hv₀
  have := dual_heckeAct (μ := μ) (ρ := π) (h : HeckeAlgebra μ).mem hs ℓ₀
  rw [hz h v₀ hv₀, map_smul, smul_eq_mul] at this
  exact this.symm
end GroundTheory.Automorphic.GodementJacquet
