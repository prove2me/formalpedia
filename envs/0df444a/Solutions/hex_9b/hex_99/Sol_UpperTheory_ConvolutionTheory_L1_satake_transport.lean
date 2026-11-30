-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.satake_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:27:14.267976+00:00
-- url     : https://prove2.me/submissions/f3dcd2d4-9ea7-489c-a2fc-1723e930d065

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_f4.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphIso
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_2f.hex_fd.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_mul_of_mem_integralGL
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_91.hex_ed.Thm_GroundTheory_Automorphic_Spherical_satake_eq_sum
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


section
noncomputable section
open MeasureTheory ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open GroundTheory.Automorphic.HeckeAlgebra
namespace UpperTheory.ConvolutionTheory.L1
variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable {n : ℕ}
section Transport
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  [MeasurableSpace (GL (Fin n) F')] [BorelSpace (GL (Fin n) F')]
  {m : Measure (GL (Fin n) F)} [m.IsHaarMeasure] {m' : Measure (GL (Fin n) F')} [m'.IsHaarMeasure]
private theorem cosetMap_injective (e : GL (Fin n) F ≃* GL (Fin n) F')
    (hK : ∀ g, e g ∈ integralGL F' n ↔ g ∈ integralGL F n) : Function.Injective (cosetMap e) := by
  intro y y' h
  have h1 := QuotientGroup.eq.1 h
  rw [← hK, map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply] at h1
  rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' y']
  exact QuotientGroup.eq.2 h1
private theorem cosetMap_surjective (e : GL (Fin n) F ≃* GL (Fin n) F')
    (hK : ∀ g, e g ∈ integralGL F' n ↔ g ∈ integralGL F n) : Function.Surjective (cosetMap e) := by
  intro x
  refine ⟨QuotientGroup.mk (e x.out), ?_⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (integralGL F' n) (e x.out)
  have hk2 : e.symm (k : GL (Fin n) F') ∈ integralGL F n := (hK _).1 (by simpa using k.2)
  rw [cosetMap, hk, map_mul, e.symm_apply_apply, QuotientGroup.mk_mul_of_mem _ hk2, QuotientGroup.out_eq']
end Transport
end UpperTheory.ConvolutionTheory.L1
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open GroundTheory.Automorphic.HeckeAlgebra
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  [MeasurableSpace (GL (Fin n) F')] [BorelSpace (GL (Fin n) F')]
  {m : Measure (GL (Fin n) F)} [m.IsHaarMeasure] {m' : Measure (GL (Fin n) F')} [m'.IsHaarMeasure]
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution (e : GL (Fin n) F ≃* GL (Fin n) F')
    (hK : ∀ g, e g ∈ integralGL F' n ↔ g ∈ integralGL F n)
    (hl : ∀ g, iwasawaExponent F' n (e g) = iwasawaExponent F n g)
    (hm : m.real (integralGL F n : Set (GL (Fin n) F)) = m'.real (integralGL F' n : Set (GL (Fin n) F')))
    (H : SphericalHecke m (F := F) (n := n)) (H' : SphericalHecke m' (F := F') (n := n))
    (hH : ∀ g, (H : HeckeAlgebra m) g = (H' : HeckeAlgebra m') (e g)) : satake m H = satake m' H' := by
  classical
  have key : ∀ y : GL (Fin n) F' ⧸ integralGL F' n, ∃ k ∈ integralGL F n,
      (cosetMap e y).out = e.symm y.out * k := fun y => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (integralGL F n) (e.symm y.out)
    exact ⟨k, k.2, hk⟩
  have hval : ∀ y, (H : HeckeAlgebra m) (cosetMap e y).out = (H' : HeckeAlgebra m') y.out := fun y => by
    obtain ⟨k, hk, h⟩ := key y
    rw [h, (HeckeAlgebraLevel.val_mem _ _ H k hk _).2, hH, e.apply_symm_apply]
  have hexp : ∀ y, iwasawaExponent F n (cosetMap e y).out = iwasawaExponent F' n y.out := fun y => by
    obtain ⟨k, hk, h⟩ := key y
    rw [h, iwasawaExponent_mul_of_mem_integralGL F n _ hk, ← hl, e.apply_symm_apply]
  rw [satake_eq_sum H ((cosetSupport H').image (cosetMap e)) ?_, satake, hm,
    Finset.sum_image (cosetMap_injective e hK).injOn]
  · simp only [hval, hexp]
  · intro x hx
    obtain ⟨y, rfl⟩ := cosetMap_surjective e hK x
    rw [hval]
    exact apply_out_eq_zero fun hy => hx (Finset.mem_image_of_mem _ hy)
end UpperTheory.ConvolutionTheory.L1
