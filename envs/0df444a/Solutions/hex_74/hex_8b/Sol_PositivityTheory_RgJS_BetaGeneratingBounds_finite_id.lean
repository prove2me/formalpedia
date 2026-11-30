-- Prove2me | solution 1 for PositivityTheory.RgJS.BetaGeneratingBounds.finite_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:51:30.796671+00:00
-- url     : https://prove2.me/submissions/45b52580-6978-411e-b064-3d3db968c627

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_StaircaseDeterminants_AlternatingJacobiTrudiOfRelation
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
import Definitions.hex_3a.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_CauchyBinet
import Definitions.hex_89.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_BetaGenerators_BetaGeneratingOfSumBound
import Theorems.hex_04.hex_3a.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_detC
import Theorems.hex_d9.hex_e6.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_ML_eq
import Theorems.hex_2e.hex_d8.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_cb_facts
import Theorems.hex_00.hex_df.Thm_AAInvW_cauchyBinet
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
theorem _root_.solution (hA : AltJT) (α : Fin m → ℂ) (b : Fin k → ℂ) (X : ℂ) (L : ℕ) :
    (ML α b X L).det = altN b (stair k) * ∑ l ∈ KL k L, gF α b X l := by
  classical
  rw [ML_eq, AAInvW.cauchyBinet (fun n : Fin L => L - 1 - (n : ℕ)) (by
    intro x y h
    have := x.2; have := y.2
    exact Fin.ext (by simp only at h; omega))]
  rw [← Finset.sum_filter]
  unfold gF
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij' (fun C _ => fun t => (C t : ℕ) - stair k t)
    (fun l hl => fun t => (⟨l t + stair k t, ((Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).2 t)⟩ : Fin L))
    ?_ ?_ ?_ ?_ ?_
  · intro C hC
    have hC' := (Finset.mem_filter.1 hC).2
    obtain ⟨h1, h2⟩ := cb_facts C hC'
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun t => ?_, fun t => ?_⟩, h2⟩
    · have := (C t).2; exact Finset.mem_range.2 (by omega)
    · show (C t : ℕ) - stair k t + stair k t < L
      have := (C t).2; have := h1 t; omega
  · intro l hl
    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    obtain ⟨-, hl3⟩ := Finset.mem_filter.1 hl1
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun s t hst => ?_⟩
    have h1 := hl2 (le_of_lt hst)
    have h2 := hl3 s
    have h3 := hl3 t
    have h4 := Fin.lt_def.1 hst
    simp only
    unfold stair at *
    omega
  · intro C hC
    obtain ⟨h1, -⟩ := cb_facts C (Finset.mem_filter.1 hC).2
    funext t
    exact Fin.ext (by simp only; have := h1 t; omega)
  · intro l hl
    funext t
    simp
  · intro C hC
    obtain ⟨h1, -⟩ := cb_facts C (Finset.mem_filter.1 hC).2
    set l : Fin k → ℕ := fun t => (C t : ℕ) - stair k t with hl
    have hCl : ∀ t, (C t : ℕ) = l t + stair k t := fun t => by simp only [hl]; have := h1 t; omega
    have eA : (Matrix.of fun a t => (Matrix.of fun i (n : Fin L) => b i ^ (n : ℕ)) a (C t)) =
        Matrix.of fun i j => b i ^ (l + stair k) j := by
      ext i j; simp only [of_apply, Pi.add_apply, hCl]
    have eB : (Matrix.of fun i t => (Matrix.of fun (n : Fin L) c => cE α X k n c) (C i) t) =
        Matrix.of fun t c : Fin k => cE α X k (l t + stair k t) c := by
      ext i j; simp only [of_apply, hCl]
    rw [eA, eB, detC]
    have hAl := hA k b l
    simp only [altN] at hAl ⊢
    rw [hAl]
    ring
end PositivityTheory.RgJS.BetaGeneratingBounds
