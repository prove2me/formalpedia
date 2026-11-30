-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.relVol_map_conj_diagPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:20.274367+00:00
-- url     : https://prove2.me/submissions/b1b2490c-8603-4d3c-a5ee-4d9a65f9decb

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_64.hex_5f.Thm_GroundTheory_Automorphic_Parabolic_relIndex_inf_map_conj_diagPow
import Theorems.hex_d4.hex_24.Thm_GroundTheory_Automorphic_Parabolic_pow_toNat_div_pow_toNat
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_04.hex_59.Thm_GroundTheory_Automorphic_Parabolic_diagPow_neg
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
    relVol (U ⊓ integralGL F n)
        ((U ⊓ integralGL F n).map (MulAut.conj (diagPow F n ν)⁻¹).toMonoidHom) =
      ∏ p : PatIdx T, (Measures.modulus (GLnLocal.uniformizer F : F) : ℝ) ^ (ν p.1.2 - ν p.1.1) := by
  set U₀ := U ⊓ integralGL F n
  have hinj : Function.Injective (MulAut.conj (diagPow F n ν)).toMonoidHom :=
    (MulAut.conj (diagPow F n ν)).injective
  have hback : (U₀.map (MulAut.conj (diagPow F n ν)⁻¹).toMonoidHom).map
      (MulAut.conj (diagPow F n ν)).toMonoidHom = U₀ := by
    rw [Subgroup.map_map]
    have : (MulAut.conj (diagPow F n ν)).toMonoidHom.comp
        (MulAut.conj (diagPow F n ν)⁻¹).toMonoidHom = MonoidHom.id (GL (Fin n) F) := by
      refine MonoidHom.ext fun x => ?_
      show diagPow F n ν * ((diagPow F n ν)⁻¹ * x * (diagPow F n ν)⁻¹⁻¹) * (diagPow F n ν)⁻¹ = x
      group
    rw [this, Subgroup.map_id]
  have h1 : U₀.relIndex (U₀.map (MulAut.conj (diagPow F n ν)⁻¹).toMonoidHom) =
      (U₀.map (MulAut.conj (diagPow F n ν)).toMonoidHom).relIndex U₀ := by
    rw [← Subgroup.relIndex_map_map_of_injective _ _ hinj, hback]
  have h2 : U₀.map (MulAut.conj (diagPow F n ν)⁻¹).toMonoidHom =
      U₀.map (MulAut.conj (diagPow F n (-ν))).toMonoidHom := by
    rw [diagPow_neg]
  unfold relVol
  rw [h1, h2, relIndex_inf_map_conj_diagPow hT hTt hU hUc ν,
    relIndex_inf_map_conj_diagPow hT hTt hU hUc (-ν), ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [Pi.neg_apply]
  rw [show -ν p.1.1 - -ν p.1.2 = -(ν p.1.1 - ν p.1.2) by ring, pow_toNat_div_pow_toNat,
    _root_.inv_zpow', neg_sub]
end GroundTheory.Automorphic.Parabolic
