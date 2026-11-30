-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.integral_centralHecke_mul_sphericalWhittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:57:39.162848+00:00
-- url     : https://prove2.me/submissions/5d288848-1cec-441b-ad6d-a18f35c45e21

import Mathlib
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Theorems.hex_4d.hex_41.Thm_GroundTheory_Automorphic_Spherical_satakeTransform_centralHecke
import Theorems.hex_bc.hex_91.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_const
import Theorems.hex_46.hex_4c.Thm_GroundTheory_Automorphic_Spherical_centralHecke_apply
import Theorems.hex_86.hex_74.Thm_GroundTheory_Automorphic_Spherical_evalAt_single
import Theorems.hex_90.hex_92.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_right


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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ψ₀ : AddChar F ℂ}
    (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1) (z : Fin n → ℂˣ) (g : GL (Fin n) F) :
    ∫ x, (centralHecke μ : HeckeAlgebra μ) x * sphericalWhittaker ψ₀ z (g * x) ∂μ =
      evalAt z (satakeTransform μ (centralHecke μ)) * sphericalWhittaker ψ₀ z g := by
  set g₀ := torusPow F n (fun _ : Fin n => (-1 : ℤ))
  have e := integral_mul_left_eq_self (μ := μ)
    (fun x => (centralHecke μ : HeckeAlgebra μ) x * sphericalWhittaker ψ₀ z (g * x)) g₀
  rw [← e]
  have hpt : (fun y => (centralHecke μ : HeckeAlgebra μ) (g₀ * y) *
      sphericalWhittaker ψ₀ z (g * (g₀ * y))) = (integralGL F n : Set (GL (Fin n) F)).indicator
        (fun _ => sphericalWhittaker ψ₀ z (g * g₀)) := by
    funext y
    rw [centralHecke_apply]
    by_cases hy : y ∈ integralGL F n
    · have hm : g₀ * y ∈ centralSet F n := by
        rw [mem_centralSet, inv_mul_cancel_left]
        exact hy
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show y ∈ (integralGL F n : Set (GL (Fin n) F))
        from hy), one_mul, ← mul_assoc, sphericalWhittaker_mul_right hψ₀ z _ hy]
    · have hm : g₀ * y ∉ centralSet F n := by
        rw [mem_centralSet, inv_mul_cancel_left]
        exact hy
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show y ∉ (integralGL F n :
        Set (GL (Fin n) F)) from hy), zero_mul]
  rw [hpt, integral_indicator (isOpen_integralGL F n).measurableSet, setIntegral_const,
    Complex.real_smul, sphericalWhittaker_mul_const hψ₀, satakeTransform_centralHecke, map_smul,
    monomial, evalAt_single, one_mul, smul_eq_mul]
  ring
end GroundTheory.Automorphic.Spherical
