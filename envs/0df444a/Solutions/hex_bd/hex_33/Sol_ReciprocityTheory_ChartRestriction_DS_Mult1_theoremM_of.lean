-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.theoremM_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:52.853931+00:00
-- url     : https://prove2.me/submissions/b2d30d3a-7bce-4134-a047-5e07f67a9947

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_da.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BesselMultiplicityOneL2
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_bf.hex_cb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SepMinors
import Definitions.hex_69.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_TheoremMOf
import Theorems.hex_0d.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_AG_ge
import Theorems.hex_d3.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beInt_integrable_of
import Theorems.hex_83.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_be_bound
import Theorems.hex_f5.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_half_ratio_le_segment_base_of_std
import Theorems.hex_59.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_minorsOn_of_DD
import Theorems.hex_ac.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_minors_DD
import Theorems.hex_8a.hex_10.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_multOne_of_minors
import Theorems.hex_31.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_w_mem
import Theorems.hex_d2.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stCut0
import Theorems.hex_5d.hex_60.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stCut1p
import Theorems.hex_1c.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stCut2
import Theorems.hex_71.hex_1e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stCut3
import Theorems.hex_6a.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stCut4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 TopH
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (hIn : UnitaryGroupStructuralFacts) (hXi : XiExists)
    (hH : StBeHerm) (hP : StBePos) (hW : StSchurW) (hS : StSInt)
    (h0 : StSchurG) (h1 : StPairs) (h1' : StBeConv) (hD1 : StBeEquiv) (h2 : StRepro) (h3 : StSmooth)
    (hF : StFrame) (h4a : StInvGroup) (h4b : StInvChar) (h4c : StInvCC) (h5 : StReps) (h6 : StTransM)
    (h7 : StSym) (h7' : StSymBeta) (h8 : StBetaInf) (h9g : StDichoG) (h9w : StDichoW) (h10 : StMixed)
    (hR : RankOneMinors) : ThmM := by
  intro k r Wp _ _ _ D X hD hX ha
  have hGN : GNIntSharp := hIn.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha0 : 0 ≤ X.a := le_trans (by unfold aM nR; positivity) ha
  obtain ⟨d, hd⟩ := h0 k r Wp D X hD hX
  have hInt := beInt_integrable_of D X hD hX ha h0 h1 h1'
  have hHV : ∀ u ∈ Vfl X, ∀ u' ∈ Vfl X, ∀ η ξ : Wp, ⟪ξ, beOp D X u u' η⟫_ℂ = ⟪beOp D X u' u ξ, η⟫_ℂ :=
    fun u hu u' hu' η ξ => hH k r Wp D X hD hX u hu u' hu' η ξ
  have hb0 : 0 ≤ X.a - AG k r - 1 := le_trans (by unfold AB; positivity) (half_ratio_le_segment_base_of_std D.k_pos ha)
  have hab : AB k r ≤ X.a - (X.a - AG k r - 1) := by
    have := AG_ge (r := r) D.k_pos; linarith
  have hbe : ∀ v ∈ Vfl X, ∃ C : ℝ, ∀ y ∈ GV k r,
      ‖beOp D X (X.σ y X.w) v‖ ≤ C * gN y ^ (X.a - AG k r - 1) := by
    intro v hv
    obtain ⟨Cp, hCp⟩ := h1 k r Wp D X hD hX d hd X.a X.a X.w (w_mem X) v hv
    rw [min_self] at hCp
    exact be_bound D X hb0 hCp (hS k r Wp D hD _ (half_ratio_le_segment_base_of_std D.k_pos ha))
  have hRep : ∀ u ∈ Vfl X, ∀ v ∈ Vfl X, beOp D X u v = (d : ℂ) • ∫ y : Mt k r,
      ⟪X.σ (Matrix.of y) X.w, u⟫_ℂ • beOp D X (X.σ (Matrix.of y) X.w) v ∂D.μG :=
    fun u hu v hv => (h2 k r Wp D X hD hX ha d hd u hu v hv).1
  have hM : MinorsOn D X := minorsOn_of_DD D X hGN ha0 hd.1 hb0 hab hbe hRep hHV
    (minors_DD hIn hXi h3 (stCut0 hIn) (stCut1p hIn) (stCut2 hIn) (stCut3 hIn) (stCut4 hIn) h8 h7' h4c h4a
      hD1 h0 h1 h1' hW hF h9g h9w h10 D X hD hX ha)
  exact multOne_of_minors D X hHV (fun u hu ξ => hP k r Wp D X hD hX ha u hu ξ) hInt
    (fun u hu u' hu' h hh m hm => (hD1 k r Wp D X hD hX u u' (hInt u hu u' hu') h hh m hm).1) hM
end ReciprocityTheory.ChartRestriction.DS.Mult1
