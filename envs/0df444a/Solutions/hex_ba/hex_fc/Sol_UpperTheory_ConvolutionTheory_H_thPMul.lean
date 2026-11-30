-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.H.thPMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:53:10.73202+00:00
-- url     : https://prove2.me/submissions/a8a0810c-6b6f-43a1-8ba0-b1f35a8ef2c5

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoShape
import Definitions.hex_1c.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_IntegralConv
import Definitions.hex_22.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThPMul
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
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
import Theorems.hex_c9.hex_e6.Thm_UpperTheory_ConvolutionTheory_H_dcoShape
import Theorems.hex_30.hex_be.Thm_UpperTheory_ConvolutionTheory_H_thMul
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
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
private theorem groupConv_sum_sum {G ι κ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (S : Finset ι) (T : Finset κ) (c : ι → ℂ) (d : κ → ℂ) (f : ι → G → ℂ) (g : κ → G → ℂ)
    (hf : ∀ i ∈ S, f i ∈ locallyConstantCompactSupport G ℂ ℂ)
    (hg : ∀ j ∈ T, g j ∈ locallyConstantCompactSupport G ℂ ℂ) :
    groupConv μ (∑ i ∈ S, c i • f i) (∑ j ∈ T, d j • g j) =
      ∑ i ∈ S, ∑ j ∈ T, (c i * d j) • groupConv μ (f i) (g j) := by
  funext x
  have hint : ∀ i ∈ S, ∀ j ∈ T,
      Integrable (fun y => (c i * d j) * (f i y * g j (y⁻¹ * x))) μ := fun i hi j hj =>
    (integrable_mul_of_mem (hf i hi)
      ((hg j hj).1.continuous.comp (continuous_inv.mul continuous_const))).const_mul _
  have h1 : ∀ y, (∑ i ∈ S, c i • f i) y * (∑ j ∈ T, d j • g j) (y⁻¹ * x) =
      ∑ i ∈ S, ∑ j ∈ T, (c i * d j) * (f i y * g j (y⁻¹ * x)) := by
    intro y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [groupConv, h1]
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hint i hi j hj]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j hj => hint i hi j hj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  rfl
end

set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
namespace UpperTheory.ConvolutionTheory.H
theorem _root_.solution :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] (r s : LaurentRing n), Dom r → Dom s →
      Dom (r * s) ∧ thP μ r ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ ∧ BiI F (thP μ r) ∧ groupConv μ (thP μ r) (thP μ s) = thP μ (r * s) := by
  intro F _ _ _ _ n _ _ μ _ r s hr hs
  classical
  have hth : ∀ a : Fin n → ℤ, Antitone a →
      th μ a ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ := fun a ha =>
    Submodule.smul_mem _ _ (dcoShape F n a ha).2.2.1
  refine ⟨fun a ha => ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, c, hc, rfl⟩ :=
      Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset r s ha)
    exact (hr b hb).add (hs c hc)
  · exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (hth a (hr a ha))
  · intro g y hy
    simp only [thP, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, th]
    constructor
    · exact Finset.sum_congr rfl fun a ha => by
        rw [((dcoShape F n a (hr a ha)).2.2.2 g y hy).1]
    · exact Finset.sum_congr rfl fun a ha => by
        rw [((dcoShape F n a (hr a ha)).2.2.2 g y hy).2]
  · have hz : ∀ a : Fin n → ℤ, (0 : ℂ) • th μ a = 0 := fun a => zero_smul _ _
    have ha : ∀ (a : Fin n → ℤ) (c d : ℂ), (c + d) • th μ a = c • th μ a + d • th μ a :=
      fun a c d => add_smul _ _ _
    have h1 : thP μ (r * s) = ∑ a ∈ r.coeff.support, ∑ b ∈ s.coeff.support,
        (r.coeff a * s.coeff b) • th μ (a + b) := by
      unfold thP
      rw [AddMonoidAlgebra.mul_def]
      simp only [AddMonoidAlgebra.coeff_finsuppSum, AddMonoidAlgebra.coeff_single]
      rw [Finsupp.sum_sum_index hz ha]
      refine Finset.sum_congr rfl fun a _ => ?_
      beta_reduce
      rw [Finsupp.sum_sum_index hz ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact Finsupp.sum_single_index (hz _)
    rw [h1]
    unfold thP Finsupp.sum
    rw [groupConv_sum_sum μ _ _ _ _ _ _ (fun a ha => hth a (hr a ha)) (fun b hb => hth b (hs b hb))]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [thMul F n μ a b (hr a ha) (hs b hb)]
end UpperTheory.ConvolutionTheory.H
