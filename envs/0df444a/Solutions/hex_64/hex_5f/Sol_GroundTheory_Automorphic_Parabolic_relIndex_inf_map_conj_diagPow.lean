-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.relIndex_inf_map_conj_diagPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:25:31.337706+00:00
-- url     : https://prove2.me/submissions/875b1330-5adc-42b9-959d-8ef153fc287f

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_0e.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_measure_box_eq_relIndex_mul
import Theorems.hex_f8.hex_45.Thm_GroundTheory_Automorphic_Parabolic_patCoord_image_inf_map_conj
import Theorems.hex_a4.hex_ce.Thm_GroundTheory_Automorphic_Parabolic_localField_modulus_eq
import Theorems.hex_39.hex_dc.Thm_GroundTheory_Automorphic_Parabolic_isCompact_inf_integralGL
import Theorems.hex_16.hex_f7.Thm_GroundTheory_Automorphic_Parabolic_relIndex_inf_left_eq
import Theorems.hex_44.hex_c3.Thm_GroundTheory_Automorphic_Parabolic_relIndex_map_conj_diagPow_ne_zero
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_46.hex_b3.Thm_GroundTheory_LocalField_addHaar_smul
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_6b.hex_c1.Thm_GroundTheory_LocalField_haarIntegers_integers
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero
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
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {γ : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
  (hT : ∀ i j, T i j → γ i < γ j) (hTt : ∀ i j k, T i j → T j k → T i k)
  {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
  (hUc : IsClosed (U : Set (GL (Fin n) F)))
include hT hTt hU hUc
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (ν : Fin n → ℤ) :
    (((U ⊓ integralGL F n).map (MulAut.conj (diagPow F n ν)).toMonoidHom).relIndex
      (U ⊓ integralGL F n) : ℝ) =
      ∏ p : PatIdx T, ((Measures.modulus (GLnLocal.uniformizer F : F) : ℝ)⁻¹) ^
        (ν p.1.1 - ν p.1.2).toNat := by
  classical
  borelize F
  set U₀ := U ⊓ integralGL F n
  set M := U₀.map (MulAut.conj (diagPow F n ν)).toMonoidHom
  let μ : Measure (PatIdx T → F) := Measure.pi fun _ => GroundTheory.LocalField.haarIntegers F
  have := Measures.metrizableSpace F
  have := Measures.sigmaCompactSpace F
  have : μ.Regular := inferInstance
  have hMc : IsCompact (M : Set (GL (Fin n) F)) := by
    rw [Subgroup.coe_map]
    exact (isCompact_inf_integralGL hT hTt hU hUc).image (conjHomeomorph _).continuous
  have hVc : IsCompact ((U₀ ⊓ M : Subgroup (GL (Fin n) F)) : Set (GL (Fin n) F)) := by
    rw [Subgroup.coe_inf]
    exact hMc.inter_left (isCompact_inf_integralGL hT hTt hU hUc).isClosed
  have hfin : (U₀ ⊓ M).relIndex U₀ ≠ 0 := by
    rw [relIndex_inf_left_eq hT hTt hU hUc]
    exact relIndex_map_conj_diagPow_ne_zero hT hTt hU hUc ν
  have key := measure_box_eq_relIndex_mul hT hU hTt μ (L := U₀ ⊓ M) inf_le_left hVc hfin
  rw [patCoord_image_inf_map_conj hT hU ν] at key
  have hbox : μ (Measures.box F (PatIdx T)) = 1 := by
    rw [Measures.box, Measure.pi_pi]
    simp [GroundTheory.LocalField.haarIntegers_integers]
  have hchart : μ (Set.univ.pi fun p : PatIdx T =>
      ((GLnLocal.uniformizer F : F) ^ (ν p.1.1 - ν p.1.2).toNat) • (𝒪[F] : Set F)) =
      ∏ p : PatIdx T, ((Measures.modulus (GLnLocal.uniformizer F : F) ^
        (ν p.1.1 - ν p.1.2).toNat : ℝ≥0) : ℝ≥0∞) := by
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hne : (GLnLocal.uniformizer F : F) ^ (ν p.1.1 - ν p.1.2).toNat ≠ 0 :=
      pow_ne_zero _ (Cartan.uniformizer_ne_zero F)
    rw [GroundTheory.LocalField.addHaar_smul _ hne, GroundTheory.LocalField.haarIntegers_integers, mul_one,
      localField_modulus_eq hne, map_pow]
  rw [hbox, hchart, relIndex_inf_left_eq hT hTt hU hUc] at key
  have key' := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_one, ENNReal.toReal_natCast] at key'
  simp only [ENNReal.coe_toReal, NNReal.coe_pow] at key'
  have hpos : (∏ p : PatIdx T, (Measures.modulus (GLnLocal.uniformizer F : F) : ℝ) ^
      (ν p.1.1 - ν p.1.2).toNat) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ ?_
    exact_mod_cast Measures.modulus_ne_zero (Cartan.uniformizer_ne_zero F)
  rw [Finset.prod_congr rfl fun p _ => inv_pow _ _, Finset.prod_inv_distrib]
  field_simp
  linarith
end GroundTheory.Automorphic.Parabolic
