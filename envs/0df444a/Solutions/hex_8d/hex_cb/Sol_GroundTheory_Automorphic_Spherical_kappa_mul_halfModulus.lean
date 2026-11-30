-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.kappa_mul_halfModulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:33:33.265221+00:00
-- url     : https://prove2.me/submissions/6cd79f81-8544-43ad-a7f1-6aa4279f0698

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_de.hex_24.Thm_GroundTheory_Automorphic_Spherical_card_pairs_add_choose
import Theorems.hex_e1.hex_93.Thm_GroundTheory_Automorphic_Spherical_lamS_apply
import Theorems.hex_46.hex_88.Thm_GroundTheory_Automorphic_Spherical_sqrtQ_sq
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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
omit [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {r : ℕ} (hr : r ≤ n) {S : Finset (Fin n)} (hS : S.card = r) :
    (kappa F S : ℂ) * halfModulus F (lamS S) = sqrtQ F ^ (r * (n - r)) := by
  classical
  have hcard : kappa F S = qF F ^ Fintype.card (Pairs S) := by
    rw [kappa, Nat.card_fun, qF, Nat.card_eq_fintype_card (α := Pairs S)]
  have hrho : rhoPair (lamS S) = (r : ℤ) * ((n : ℤ) - 1) - 2 * ∑ i ∈ S, ((i : ℕ) : ℤ) := by
    rw [rhoPair]
    simp only [lamS_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have h2 : ((S.card.choose 2 : ℕ) : ℤ) * 2 = (r : ℤ) * ((r : ℤ) - 1) := by
    rw [hS]
    have h := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self r)
    rw [← Nat.choose_two_right] at h
    rcases Nat.eq_zero_or_pos r with h0 | hr0
    · subst h0
      simp
    · have : ((r.choose 2 * 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by rw [h]
      push_cast [Nat.cast_sub hr0] at this
      linarith
  have h3 : ((∑ i ∈ S, (n - 1 - (i : ℕ)) : ℕ) : ℤ) =
      (r : ℤ) * ((n : ℤ) - 1) - ∑ i ∈ S, ((i : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Finset.sum_congr rfl fun (i : Fin n) (_ : i ∈ S) =>
      (show ((n - 1 - (i : ℕ) : ℕ) : ℤ) = ((n : ℤ) - 1) - ((i : ℕ) : ℤ) by have := i.2; omega)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul]
    ring
  have h1 : (Fintype.card (Pairs S) : ℤ) + (S.card.choose 2 : ℕ) =
      ((∑ i ∈ S, (n - 1 - (i : ℕ)) : ℕ) : ℤ) := by
    exact_mod_cast card_pairs_add_choose S
  rw [hcard, halfModulus_eq, Nat.cast_pow, ← sqrtQ_sq, ← pow_mul, ← zpow_natCast (sqrtQ F) (2 * _),
    ← zpow_add₀ sqrtQ_ne_zero, ← zpow_natCast]
  congr 1
  rw [hrho]
  push_cast [Nat.cast_sub hr]
  linarith
end GroundTheory.Automorphic.Spherical
