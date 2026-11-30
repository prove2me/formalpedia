-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_adj_ff084fd1ca29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:37:16.536376+00:00
-- url     : https://prove2.me/submissions/64708efc-b3a6-4a0c-8e91-87be063ce2d0

import Mathlib
import Definitions.hex_71.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedEffectiveSection
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_96.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivCycleEqZeroOfFormNotMem
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
import Theorems.hex_b2.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_cellRes_34fbd533e4c1
import Theorems.hex_f8.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_res_eq_of_pair_53fdd747e502
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_8c.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellMon_mono_db6bb9ec07e6
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver F ι)}
variable [V.IsPrime]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
theorem _root_.solution {z : KH.CechC F ι (MRingOver F ι ⧸ V) 0}
    (hz : KH.cechD F ι (MRingOver F ι ⧸ V) 0 z = 0) (c c' : ∀ k, ι k) (k : K) (j : ι k)
    (hc' : c' = Function.update c k j) (hc : ∀ l, (X ⟨l, c l⟩ : MRingOver F ι) ∉ V)
    (hj : (X ⟨k, j⟩ : MRingOver F ι) ∉ V) (h₁ : KH.cellMon F (chart c).1 ≤ V.primeCompl)
    (h₂ : KH.cellMon F (chart c').1 ≤ V.primeCompl) :
    toFrac _ h₁ (z (chart c)) = toFrac _ h₂ (z (chart c')) := by
  by_cases hjc : j = c k
  · have e : c' = c := by rw [hc', hjc, Function.update_eq_self]
    subst e
    rfl
  · subst hc'
    have hP : KH.cellMon F (pairCell c k j hjc).1 ≤ V.primeCompl := by
      refine cellMon_le_primeCompl fun l i hi => ?_
      by_cases hl : l = k
      · subst hl
        simp only [pairCell, Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hc _
        · exact hj
      · simp only [pairCell, Function.update_of_ne hl, Finset.mem_singleton] at hi
        subst hi
        exact hc l
    have hle₁ : KH.cellMon F (chart c).1 ≤ KH.cellMon F (pairCell c k j hjc).1 := by
      refine GenTwistGenerated.cellMon_mono fun l => ?_
      by_cases hl : l = k
      · subst hl
        simp [chart, pairCell]
      · simp [chart, pairCell, Function.update_of_ne hl]
    have hle₂ : KH.cellMon F (chart (Function.update c k j)).1 ≤ KH.cellMon F (pairCell c k j hjc).1 := by
      refine GenTwistGenerated.cellMon_mono fun l => ?_
      by_cases hl : l = k
      · subst hl
        simp [chart, pairCell]
      · simp [chart, pairCell, Function.update_of_ne hl]
    have e := congrArg (toFrac _ hP) (res_eq_of_pair c k j hjc z hz)
    rwa [toFrac_cellRes hle₁, toFrac_cellRes hle₂] at e
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
