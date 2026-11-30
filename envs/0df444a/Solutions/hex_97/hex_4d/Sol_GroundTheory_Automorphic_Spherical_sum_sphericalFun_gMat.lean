-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.sum_sphericalFun_gMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:48:51.307492+00:00
-- url     : https://prove2.me/submissions/ea7f4ceb-9a09-4ea5-8315-59f4072b1f43

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Automorphic_Spherical_sphericalFun_mul_right
import Theorems.hex_e8.hex_7d.Thm_GroundTheory_Automorphic_Spherical_integral_mul_sphericalFun
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_b8.hex_8b.Thm_GroundTheory_Automorphic_Spherical_integral_minusculeHecke_mul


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
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra Parabolic AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue'
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z : Fin n → ℂˣ) (r : ℕ) (y : GL (Fin n) F) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∑ c : Pairs S → 𝓀[F],
        sphericalFun (paramChar F z) (y * gMat S c) =
      (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ)⁻¹ *
        evalAt z (satakeTransform μ (minusculeHecke μ r)) * sphericalFun (paramChar F z) y := by
  have hK : (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (measureReal_compactOpen_pos μ (isCompact_integralGL F n) (isOpen_integralGL F n)).ne'
  have h1 := integral_minusculeHecke_mul (μ := μ)
    (fun g k hk => sphericalFun_mul_right (isUnramified_paramChar z) g hk) y r
  rw [integral_mul_sphericalFun] at h1
  rw [mul_assoc, h1, ← mul_assoc, inv_mul_cancel₀ hK, one_mul]
end GroundTheory.Automorphic.Spherical
