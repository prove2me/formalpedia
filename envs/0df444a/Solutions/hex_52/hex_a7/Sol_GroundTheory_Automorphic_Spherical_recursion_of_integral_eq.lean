-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.recursion_of_integral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:49:59.388919+00:00
-- url     : https://prove2.me/submissions/d7d5f812-689b-4113-bded-87de717bd5dd

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_f6.hex_fb.Thm_GroundTheory_Automorphic_Spherical_evalAt_satakeTransform_minusculeHecke
import Theorems.hex_b8.hex_8b.Thm_GroundTheory_Automorphic_Spherical_integral_minusculeHecke_mul
import Theorems.hex_bd.hex_c7.Thm_GroundTheory_Automorphic_Spherical_sum_gMat_torusPow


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
theorem _root_.solution (z : Fin n → ℂˣ) {f : GL (Fin n) F → ℂ}
    (hfK : ∀ g, ∀ k ∈ integralGL F n, f (g * k) = f g)
    (hfN : ∀ u ∈ unipotent F n ⊓ integralGL F n, ∀ g, f (u * g) = f g)
    {l : Fin n → ℤ} (hl : Antitone l) {r : ℕ} (hr : r ≤ n)
    (heig : ∫ x, (minusculeHecke μ r : HeckeAlgebra μ) x * f (torusPow F n l * x) ∂μ =
      evalAt z (satakeTransform μ (minusculeHecke μ r)) * f (torusPow F n l)) :
    sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r) * f (torusPow F n l) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (kappa F S : ℂ) * f (torusPow F n (l + lamS S)) := by
  have hK : (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (measureReal_compactOpen_pos μ (isCompact_integralGL F n) (isOpen_integralGL F n)).ne'
  rw [integral_minusculeHecke_mul hfK, evalAt_satakeTransform_minusculeHecke z hr] at heig
  rw [← Finset.sum_congr rfl fun S _ => sum_gMat_torusPow hfN hl S]
  apply mul_left_cancel₀ hK
  rw [heig]
  ring
end GroundTheory.Automorphic.Spherical
