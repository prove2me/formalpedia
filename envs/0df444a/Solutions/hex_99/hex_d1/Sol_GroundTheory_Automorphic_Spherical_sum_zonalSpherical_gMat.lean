-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.sum_zonalSpherical_gMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:50:17.651551+00:00
-- url     : https://prove2.me/submissions/4e51b364-f699-4805-810c-749e60ab6950

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Theorems.hex_97.hex_4d.Thm_GroundTheory_Automorphic_Spherical_sum_sphericalFun_gMat
import Theorems.hex_6a.hex_f4.Thm_GroundTheory_Automorphic_Spherical_integrable_indicator_mul_sphericalFun
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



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
theorem _root_.solution (z : Fin n → ℂˣ) (r : ℕ) (g : GL (Fin n) F) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∑ c : Pairs S → 𝓀[F],
        zonalSpherical μ z (g * gMat S c) =
      (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ)⁻¹ *
        evalAt z (satakeTransform μ (minusculeHecke μ r)) * zonalSpherical μ z g := by
  set c₀ := (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ)⁻¹
  set ind := (integralGL F n : Set (GL (Fin n) F)).indicator (fun _ => (1 : ℂ))
  set P := (Finset.univ : Finset (Fin n)).powersetCard r
  have hint : ∀ g' : GL (Fin n) F,
      Integrable (fun x => ind x * sphericalFun (paramChar F z) (x * g')) μ :=
    fun g' => integrable_indicator_mul_sphericalFun z g'
  have e1 : (∑ S ∈ P, ∑ c : Pairs S → 𝓀[F],
      ∫ x, ind x * sphericalFun (paramChar F z) (x * (g * gMat S c)) ∂μ) =
      ∫ x, ∑ S ∈ P, ∑ c : Pairs S → 𝓀[F],
        ind x * sphericalFun (paramChar F z) (x * (g * gMat S c)) ∂μ := by
    have e := integral_finsetSum (μ := μ) (f := fun S x => ∑ c : Pairs S → 𝓀[F],
      ind x * sphericalFun (paramChar F z) (x * (g * gMat S c))) P
      (fun S _ => integrable_finset_sum _ fun c _ => hint _)
    rw [e]
    refine Finset.sum_congr rfl fun S _ => ?_
    have e' := integral_finsetSum (μ := μ) (f := fun c x =>
      ind x * sphericalFun (paramChar F z) (x * (g * gMat S c))) Finset.univ (fun c _ => hint _)
    rw [e']
  have e2 : ∀ x, ∑ S ∈ P, ∑ c : Pairs S → 𝓀[F],
      ind x * sphericalFun (paramChar F z) (x * (g * gMat S c)) =
      c₀ * evalAt z (satakeTransform μ (minusculeHecke μ r)) *
        (ind x * sphericalFun (paramChar F z) (x * g)) := by
    intro x
    simp only [← Finset.mul_sum, ← mul_assoc x g]
    rw [sum_sphericalFun_gMat (μ := μ)]
    ring
  simp only [zonalSpherical, ← Finset.mul_sum]
  rw [e1]
  simp_rw [e2]
  rw [integral_const_mul]
  ring
end GroundTheory.Automorphic.Spherical
