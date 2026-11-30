-- Prove2me | solution 1 for PositivityTheory.RgJS.complete_homogeneous_generating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:46:52.101694+00:00
-- url     : https://prove2.me/submissions/38fd8bd3-f5a4-4463-8d7b-f01f7c6958c3

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_2e.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_HGenerators_CompleteHomogeneousGenerating
import Theorems.hex_47.hex_5e.Thm_PositivityTheory_RgJS_completeHomogeneousGenerating_pi_hasSum
import Theorems.hex_e0.hex_0a.Thm_PositivityTheory_RgJS_completeHomogeneousGenerating_card_le
import Theorems.hex_41.hex_62.Thm_PositivityTheory_RgJS_completeHomogeneousGenerating_term_eq
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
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
open Finset
open PositivityTheory PositivityTheory.RgJS
open completeHomogeneousGenerating
namespace PositivityTheory.RgJS
theorem _root_.solution : HGen := by
  intro m α u A hA hα hAu
  have hr : ∀ i, ‖α i * u‖ < 1 := fun i => by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hα i) (norm_nonneg u)) hAu
  refine ⟨?_, fun p => ?_⟩
  · obtain ⟨-, hH⟩ := pi_hasSum m (fun i n => (α i * u) ^ n) (fun i => by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hr i))
    have hprod : (∏ i, ∑' n, (α i * u) ^ n) = ∏ i, (1 - α i * u)⁻¹ :=
      Finset.prod_congr rfl fun i _ => tsum_geometric_of_norm_lt_one (hr i)
    rw [hprod] at hH
    have hF := hH.tsum_fiberwise (fun k : Fin m → ℕ => ∑ i, k i)
    have hset : ∀ c : ℕ, ((fun k : Fin m → ℕ => ∑ i, k i) ⁻¹' {c}) =
        ↑(Finset.Nat.antidiagonalTuple m c) := by
      intro c
      ext k
      simp [Finset.Nat.mem_antidiagonalTuple]
    have hfun : (fun c : ℕ => hN c α * u ^ c) = fun c =>
        ∑' b : ↑((fun k : Fin m → ℕ => ∑ i, k i) ⁻¹' {c}), ∏ i, (α i * u) ^ (b : Fin m → ℕ) i := by
      funext c
      rw [hset c]
      exact ((Finset.tsum_subtype' _ (fun k : Fin m → ℕ => ∏ i, (α i * u) ^ k i)).trans
        (term_eq m α u c)).symm
    rw [hfun]
    exact hF
  · have hterm : ∀ k ∈ Finset.Nat.antidiagonalTuple m p, ‖∏ i, α i ^ k i‖ ≤ A ^ p := by
      intro k hk
      rw [Finset.Nat.mem_antidiagonalTuple] at hk
      rw [norm_prod, ← hk, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hα i) _
    calc ‖hN p α‖ ≤ ∑ k ∈ Finset.Nat.antidiagonalTuple m p, ‖∏ i, α i ^ k i‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Nat.antidiagonalTuple m p, A ^ p := Finset.sum_le_sum hterm
      _ = ((Finset.Nat.antidiagonalTuple m p).card : ℝ) * A ^ p := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p + 1 : ℕ) : ℝ) ^ m * A ^ p :=
        mul_le_mul_of_nonneg_right (card_le m p) (pow_nonneg hA _)
end PositivityTheory.RgJS
