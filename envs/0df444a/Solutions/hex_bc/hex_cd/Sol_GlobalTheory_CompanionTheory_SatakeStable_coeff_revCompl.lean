-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeStable.coeff_revCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:55:01.210802+00:00
-- url     : https://prove2.me/submissions/9d0e25c0-87b1-485f-add7-1e525a5ba7f2

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
import Theorems.hex_87.hex_e6.Thm_GlobalTheory_CompanionTheory_SatakeStable_mem_revCompl
import Theorems.hex_31.hex_e1.Thm_GlobalTheory_CompanionTheory_SatakeStable_coeff_mul_mul
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_31.hex_7f.Thm_GroundTheory_Automorphic_Iwasawa_coe_torusPow
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_ec.hex_8d.Thm_GroundTheory_Automorphic_Spherical_mem_integralGL_of_forall_mem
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
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {v : V}
namespace GlobalTheory.CompanionTheory.SatakeStable
theorem _root_.solution (hU : Unit' ρ B) (hv : ∀ g ∈ integralGL F n, ρ g v = v)
    (S : Finset (Fin n)) :
    B v (ρ (torusPow F n (lamS (revCompl S))) v) = B v (ρ (torusPow F n (lamS Sᶜ)) v) := by
  let P : Matrix (Fin n) (Fin n) F := (Fin.revPerm : Equiv.Perm (Fin n)).toPEquiv.toMatrix
  have hPP : P * P = 1 := by
    simp only [P]
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
    have hrr : (Fin.revPerm : Equiv.Perm (Fin n)).trans Fin.revPerm = Equiv.refl _ := by
      ext i
      simp
    rw [hrr, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  let w : GL (Fin n) F := ⟨P, P, hPP, hPP⟩
  have hw : w ∈ integralGL F n := by
    apply GroundTheory.Automorphic.Spherical.mem_integralGL_of_forall_mem
    · intro i j
      show P i j ∈ _
      simp only [P, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · show (ValuativeRel.valuation F) P.det = 1
      have hdet : P.det = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : F) :=
        Matrix.det_permutation _
      rw [hdet]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
        simp [h]
  have hconj : torusPow F n (lamS (revCompl S)) = w * torusPow F n (lamS Sᶜ) * w⁻¹ := by
    ext i j
    rw [Units.val_mul, Units.val_mul, GroundTheory.Automorphic.Iwasawa.coe_torusPow,
      GroundTheory.Automorphic.Iwasawa.coe_torusPow]
    show (Matrix.diagonal _ : Matrix (Fin n) (Fin n) F) i j = (P * Matrix.diagonal _ * P : Matrix (Fin n) (Fin n) F) i j
    rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
    simp only [Matrix.diagonal_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_inj, lamS,
      mem_revCompl, Finset.mem_compl]
    all_goals simp [Matrix.submatrix_apply, Matrix.diagonal_apply, Fin.rev_inj]
  rw [hconj, coeff_mul_mul hU hv hw (inv_mem hw)]
end GlobalTheory.CompanionTheory.SatakeStable
