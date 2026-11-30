-- Prove2me | solution 1 for PositivityTheory.RgJS.BetaGeneratingBounds.entry_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:49:12.245662+00:00
-- url     : https://prove2.me/submissions/89fbb97d-3f77-4f44-a446-f58809c657e8

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_StaircaseDeterminants_AlternatingJacobiTrudiOfRelation
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
import Definitions.hex_3a.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_CauchyBinet
import Definitions.hex_89.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_BetaGenerators_BetaGeneratingOfSumBound
import Theorems.hex_4b.hex_35.Thm_P2M_PositivityTheory_RgJS_BetaGeneratingBounds_hZ_neg__45e7f232d9a5
import Theorems.hex_74.hex_01.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_hZ_nat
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
open Finset Matrix Filter Topology GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.BetaGeneratingBounds
variable {m k : ℕ}
namespace PositivityTheory.RgJS.BetaGeneratingBounds
theorem _root_.solution (α : Fin m → ℂ) (b : Fin k → ℂ) (X : ℂ) (i c : Fin k) {H : ℂ}
    (hH : HasSum (fun p => hN p α * (b i * X) ^ p) H) :
    Tendsto (fun L => ML α b X L i c) atTop (𝓝 (H * b i ^ stair k c)) := by
  set s := stair k c with hs
  have e : ∀ L, s ≤ L → ML α b X L i c = (∑ p ∈ range (L - s), hN p α * (b i * X) ^ p) * b i ^ s := by
    intro L hL
    simp only [ML, of_apply]
    rw [show L = s + (L - s) by omega, Finset.sum_range_add, Nat.add_sub_cancel_left]
    have h0 : ∑ n ∈ range s, b i ^ n * cE α X k n c = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have := Finset.mem_range.1 hn
      rw [cE, hZ_neg' α (by rw [← hs]; omega), zero_mul, mul_zero]
    rw [h0, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cE, ← hs, show ((s + p : ℕ) : ℤ) - (s : ℕ) = (p : ℤ) by push_cast; ring, hZ_nat,
      show s + p - s = p by omega, pow_add, mul_pow]
    ring
  have h1 : Tendsto (fun L => (∑ p ∈ range (L - s), hN p α * (b i * X) ^ p) * b i ^ s) atTop (𝓝 (H * b i ^ s)) :=
    ((hH.tendsto_sum_nat).comp (tendsto_sub_atTop_nat s)).mul_const _
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop s] with L hL
  exact (e L hL).symm
end PositivityTheory.RgJS.BetaGeneratingBounds
