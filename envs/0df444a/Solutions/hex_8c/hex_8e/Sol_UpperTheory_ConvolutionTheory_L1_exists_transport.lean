-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:32:52.54872+00:00
-- url     : https://prove2.me/submissions/3c477eaa-5eb6-4660-9da0-dcec91515ee6

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_f4.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphIso
import Theorems.hex_32.hex_64.Thm_UpperTheory_ConvolutionTheory_L1_satakeTransform_transport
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
open MeasureTheory ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open GroundTheory.Automorphic.HeckeAlgebra
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable {n : ℕ}
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution [MeasurableSpace (GL (Fin n) F')] [BorelSpace (GL (Fin n) F')]
    {m' : Measure (GL (Fin n) F')} [m'.IsHaarMeasure] (e : GL (Fin n) F ≃ₜ* GL (Fin n) F')
    (hK : ∀ g, e g ∈ integralGL F' n ↔ g ∈ integralGL F n)
    (hl : ∀ g, iwasawaExponent F' n (e g) = iwasawaExponent F n g) (hq : qF F' = qF F)
    (h1 : m' (integralGL F' n : Set (GL (Fin n) F')) = 1) (H' : SphericalHecke m' (F := F') (n := n)) :
    ∃ (_ : MeasurableSpace (GL (Fin n) F)) (_ : BorelSpace (GL (Fin n) F))
      (m : Measure (GL (Fin n) F)) (_ : m.IsHaarMeasure), m (integralGL F n : Set (GL (Fin n) F)) = 1 ∧
      ∃ H : SphericalHecke m (F := F) (n := n), (∀ x, (H : HeckeAlgebra m) x = (H' : HeckeAlgebra m') (e x)) ∧
        satakeTransform m H = satakeTransform m' H' := by
  borelize (GL (Fin n) F)
  let m : Measure (GL (Fin n) F) := Measure.map e.symm m'
  haveI hm : m.IsHaarMeasure := (e.symm.toMulEquiv).isHaarMeasure_map m' e.symm.continuous e.continuous
  have hset : (e.symm ⁻¹' (integralGL F n : Set (GL (Fin n) F))) = (integralGL F' n : Set (GL (Fin n) F')) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe]
    rw [← hK, e.apply_symm_apply]
  have hmK : m (integralGL F n : Set (GL (Fin n) F)) = m' (integralGL F' n : Set (GL (Fin n) F')) := by
    change Measure.map e.symm m' _ = _
    rw [Measure.map_apply (map_continuous e.symm).measurable (isOpen_integralGL F n).measurableSet, hset]
  let f : HeckeAlgebra m := HeckeAlgebra.mk m (fun x => (H' : HeckeAlgebra m') (e x))
    ⟨(H' : HeckeAlgebra m').mem.1.comp_continuous e.continuous,
      (H' : HeckeAlgebra m').mem.2.comp_homeomorph e.toHomeomorph⟩
  have hf : f ∈ biInvariant m (integralGL F n) := fun k hk x => by
    have hk' := (hK k).2 hk
    exact ⟨by
      change (H' : HeckeAlgebra m') (e (k * x)) = (H' : HeckeAlgebra m') (e x)
      rw [map_mul]
      exact (HeckeAlgebraLevel.val_mem _ _ H' _ hk' _).1, by
      change (H' : HeckeAlgebra m') (e (x * k)) = (H' : HeckeAlgebra m') (e x)
      rw [map_mul]
      exact (HeckeAlgebraLevel.val_mem _ _ H' _ hk' _).2⟩
  refine ⟨_, inferInstance, m, hm, hmK.trans h1, HeckeAlgebraLevel.mk _ _ f hf, fun _ => rfl, ?_⟩
  exact satakeTransform_transport e.toMulEquiv hK hl hq (by simp [Measure.real, hmK]) _ H' fun _ => rfl
end UpperTheory.ConvolutionTheory.L1
