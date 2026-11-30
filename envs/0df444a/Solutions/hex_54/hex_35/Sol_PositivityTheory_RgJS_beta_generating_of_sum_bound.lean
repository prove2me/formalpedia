-- Prove2me | solution 1 for PositivityTheory.RgJS.beta_generating_of_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:53:27.503343+00:00
-- url     : https://prove2.me/submissions/e93281a0-dbb5-4c05-b5b9-c495179daa61

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_StaircaseDeterminants_AlternatingJacobiTrudiOfRelation
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
import Definitions.hex_3a.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_CauchyBinet
import Definitions.hex_89.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_BetaGenerators_BetaGeneratingOfSumBound
import Theorems.hex_74.hex_8b.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_finite_id
import Theorems.hex_aa.hex_cf.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_KL_mono
import Theorems.hex_b7.hex_bc.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_KL_exh
import Theorems.hex_58.hex_86.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_entry_lim
import Theorems.hex_62.hex_38.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_altN_ne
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
import Theorems.hex_22.hex_85.Thm_PositivityTheory_RgJS_alternating_jacobi_trudi_of_relation
import Theorems.hex_ea.hex_22.Thm_PositivityTheory_RgJS_elementary_relation_of_generating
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
open BetaGeneratingBounds
namespace PositivityTheory.RgJS
theorem _root_.solution : HGen → SumBd → SchurJT → BetaGen := by
  intro hG hS hJ m k α β X A B hA hB hα hβ hX hd
  have hAlt : AltJT := alternating_jacobi_trudi_of_relation (elementary_relation_of_generating hG)
  set b : Fin k → ℂ := fun j => (β j : ℂ) with hb
  have hbinj : Function.Injective b := fun j j' h => by
    by_contra hne
    exact hd hne h
  have hterm : ∀ l : {l : Fin k → ℕ // Antitone l},
      jt α l.1 * evalAt β (schur fun j => (l.1 j : ℤ)) * X ^ (∑ j, l.1 j) = gF α b X l.1 := by
    intro l
    rw [gF, if_pos l.2, hJ k β l.1]
  obtain ⟨hsum, hbdα⟩ := hS m k A B ‖X‖ hA hB (norm_nonneg _) hX
  have hbdβ := (hS k k B B 0 hB hB le_rfl (by simp)).2 b hβ
  have hsumF : Summable (fun l : {l : Fin k → ℕ // Antitone l} => gF α b X l.1) := by
    refine Summable.of_norm_bounded hsum fun l => ?_
    rw [gF, if_pos l.2, norm_mul, norm_mul, norm_pow]
    have h1 := hbdα α hα l.1
    have h2 := hbdβ l.1
    have h0 : 0 ≤ cjt m A l.1 := (norm_nonneg _).trans h1
    have h0' : 0 ≤ cjt k B l.1 := (norm_nonneg _).trans h2
    gcongr
  have hind : {l : Fin k → ℕ | Antitone l}.indicator (gF α b X) = gF α b X := by
    funext l
    by_cases h : Antitone l
    · simp [Set.indicator, h]
    · simp [Set.indicator, h, gF]
  have hsumAll : Summable (gF α b X) := by
    rw [← hind, ← summable_subtype_iff_indicator]
    exact hsumF
  set Hs : Fin k → ℂ := fun i => ∏ a, (1 - α a * (b i * X))⁻¹ with hHs
  have hH : ∀ i, HasSum (fun p => hN p α * (b i * X) ^ p) (Hs i) := by
    intro i
    refine (hG m α (b i * X) A hA.le hα ?_).1
    rw [norm_mul]
    have h1 : ‖b i‖ ≤ B := hβ i
    calc A * (‖b i‖ * ‖X‖) ≤ A * (B * ‖X‖) := by gcongr
      _ = ‖X‖ * A * B := by ring
      _ < 1 := hX
  have hlimM : Tendsto (fun L => ML α b X L) atTop (𝓝 (Matrix.of fun i c => Hs i * b i ^ stair k c)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun c => entry_lim α b X i c (hH i)
  have hlim1 : Tendsto (fun L => (ML α b X L).det) atTop (𝓝 (Matrix.of fun i c => Hs i * b i ^ stair k c).det) :=
    ((continuous_id.matrix_det).tendsto _).comp hlimM
  have hdet : (Matrix.of fun i c => Hs i * b i ^ stair k c).det = (∏ i, Hs i) * altN b (stair k) := by
    have := det_mul_column Hs (Matrix.of fun i c => b i ^ stair k c)
    simp only [of_apply] at this
    rw [this]
    rfl
  rw [hdet] at hlim1
  have hlim2 : Tendsto (fun L => altN b (stair k) * ∑ l ∈ KL k L, gF α b X l) atTop
      (𝓝 (altN b (stair k) * ∑' l, gF α b X l)) :=
    (hsumAll.hasSum.comp (tendsto_atTop_finset_of_monotone KL_mono KL_exh)).const_mul _
  have hlim1' : Tendsto (fun L => altN b (stair k) * ∑ l ∈ KL k L, gF α b X l) atTop
      (𝓝 ((∏ i, Hs i) * altN b (stair k))) := by
    refine hlim1.congr fun L => ?_
    exact finite_id hAlt α b X L
  have heq := tendsto_nhds_unique hlim2 hlim1'
  have htsum : ∑' l, gF α b X l = ∏ i, Hs i := by
    have hne := altN_ne hbinj
    apply mul_left_cancel₀ hne
    rw [heq, mul_comm]
  have hall : HasSum (gF α b X) (∏ i, Hs i) := htsum ▸ hsumAll.hasSum
  rw [← hind] at hall
  have hsub : HasSum (fun l : {l : Fin k → ℕ // Antitone l} => gF α b X l.1) (∏ i, Hs i) :=
    (hasSum_subtype_iff_indicator).2 hall
  have e2 : (∏ i, Hs i) = ∏ i, ∏ j, (1 - α i * β j * X)⁻¹ := by
    simp only [hHs, hb]
    rw [Finset.prod_comm]
    simp only [mul_assoc]
  rw [← e2]
  convert hsub using 1
  funext l
  exact hterm l
end PositivityTheory.RgJS
