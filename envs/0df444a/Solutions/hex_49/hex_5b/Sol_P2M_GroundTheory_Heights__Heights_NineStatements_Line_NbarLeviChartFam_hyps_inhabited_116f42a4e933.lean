-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_Line_NbarLeviChartFam_hyps_inhabited_116f42a4e933
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:50.924135+00:00
-- url     : https://prove2.me/submissions/c1a80ec6-1f5d-40f7-973a-c75b16236c5c

import Mathlib
import Definitions.hex_4e.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarChartSemiposFam
import Definitions.hex_25.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarLeviChart
import Definitions.hex_d3.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartFam
import Theorems.hex_7c.hex_df.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_discL_mem_59965e57d413
import Theorems.hex_87.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_isConeTangent_velL_b462662a8a49
import Theorems.hex_59.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projL_discL_mem_mid_8330e07b9e93
import Theorems.hex_b2.hex_62.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_hyps_of_setting_aedb5ca6dffa
import Theorems.hex_5b.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarChartSemiposFam_hyps_of_setting_a304090a0e1f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E}
open GroundTheory.Heights₂.Heights.NineStatements.Line
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GroundTheory.Heights₂.Heights.NineStatements.Line
namespace NbarLeviChartFam
theorem _root_.solution :
    ∃ t : ℝ, 0 < t ∧ (projLineFamilySetting II hII).M.atlas.Smooth ((projLineFamilySetting II hII).S.regWeight t) ∧
    LowerBoundFree.Line.discL 0 ∈ mcPts (mCoordIdeal (LowerBoundFree.Line.lineData II hII).y) ∧
    IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (LowerBoundFree.Line.lineData II hII).y)
      (LowerBoundFree.Line.discL 0) LowerBoundFree.Line.velL ∧
    ∃ k : Fin (projLineFamilySetting II hII).S.R.N,
      (projLineFamilySetting II hII).M.proj (LowerBoundFree.Line.discL 0) ∈ (projLineFamilySetting II hII).S.R.mid k := by
  obtain ⟨t, -, ht, hs, -⟩ := NineStatements.NbarChartSemiposFam.hyps_of_setting (projLineFamilySetting II hII) one_pos
  exact ⟨t, ht, hs, LowerBoundFree.Line.discL_mem 0, LowerBoundFree.Line.isConeTangent_velL, (0 : Fin 2),
    LowerBoundFree.Line.projL_discL_mem_mid⟩
end NbarLeviChartFam
end GroundTheory.Heights₂.Heights.NineStatements.Line
