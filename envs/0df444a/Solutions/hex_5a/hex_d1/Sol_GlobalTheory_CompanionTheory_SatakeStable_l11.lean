-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeStable.l11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:05:30.647792+00:00
-- url     : https://prove2.me/submissions/424ab77f-584f-4d47-93d9-2a9489f9275b

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
import Theorems.hex_0c.hex_bc.Thm_GlobalTheory_CompanionTheory_SatakeStable_revCompl_revCompl
import Theorems.hex_4b.hex_ab.Thm_GlobalTheory_CompanionTheory_SatakeStable_card_revCompl
import Theorems.hex_ff.hex_e6.Thm_GlobalTheory_CompanionTheory_SatakeStable_kappa_revCompl
import Theorems.hex_bc.hex_cd.Thm_GlobalTheory_CompanionTheory_SatakeStable_coeff_revCompl
import Theorems.hex_72.hex_2e.Thm_GlobalTheory_CompanionTheory_SatakeStable_coeff_compl
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_CompanionTheory_SatakeStable_sum_kappa
import Theorems.hex_ae.hex_eb.Thm_GlobalTheory_CompanionTheory_SatakeStable_conj_sqrtQ_pow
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
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SatakeStable
namespace GlobalTheory.CompanionTheory.SatakeStable
theorem _root_.solution : liftZP_unit := by
  unfold liftZP_unit
  intro F _ _ _ _ n V _ _ ρ B hU v z hv0 hH r hr
  have hA := sum_kappa hU hH hr
  have hB := sum_kappa hU hH (Nat.sub_le n r)
  have hsum : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      (kappa F S : ℂ) * (evalAt z (esymmL n n) * starRingEnd ℂ (B v (ρ (torusPow F n (lamS S)) v))) =
      sqrtQ F ^ ((n - r) * (n - (n - r))) * evalAt z (esymmL n (n - r)) * B v v := by
    rw [← hB]
    refine Finset.sum_nbij' revCompl revCompl ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by rw [card_revCompl, hS.2]⟩
    · intro T hT
      rw [Finset.mem_powersetCard] at hT ⊢
      exact ⟨Finset.subset_univ _, by rw [card_revCompl, hT.2, Nat.sub_sub_self hr]⟩
    · intro S _
      exact revCompl_revCompl S
    · intro T _
      exact revCompl_revCompl T
    · intro S _
      rw [kappa_revCompl, coeff_revCompl hU hH.1, coeff_compl hU hH]
  have hL : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      (kappa F S : ℂ) * (evalAt z (esymmL n n) * starRingEnd ℂ (B v (ρ (torusPow F n (lamS S)) v))) =
      evalAt z (esymmL n n) * starRingEnd ℂ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (kappa F S : ℂ) * B v (ρ (torusPow F n (lamS S)) v)) := by
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [map_mul, map_natCast]
    ring
  rw [hL, hA, map_mul, map_mul, conj_sqrtQ_pow, hU.1 v v] at hsum
  have hk : (n - r) * (n - (n - r)) = r * (n - r) := by rw [Nat.sub_sub_self hr, mul_comm]
  rw [hk] at hsum
  have hsq : sqrtQ F ≠ 0 := by
    have hq : qF F ≠ 0 := Nat.card_pos.ne'
    unfold sqrtQ
    simpa using hq
  have hb : B v v ≠ 0 := by
    intro h
    have h' := hU.2.1 v hv0
    rw [h, Complex.zero_re] at h'
    exact lt_irrefl 0 h'
  have key : (starRingEnd ℂ (evalAt z (esymmL n r)) * evalAt z (esymmL n n) -
      evalAt z (esymmL n (n - r))) * (sqrtQ F ^ (r * (n - r)) * B v v) = 0 := by
    linear_combination hsum
  rcases mul_eq_zero.mp key with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero (pow_ne_zero _ hsq) hb)
end GlobalTheory.CompanionTheory.SatakeStable
