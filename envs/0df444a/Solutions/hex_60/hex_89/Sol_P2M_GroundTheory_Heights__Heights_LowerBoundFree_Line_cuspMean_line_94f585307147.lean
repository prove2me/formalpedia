-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cuspMean_line_94f585307147
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:43:28.269405+00:00
-- url     : https://prove2.me/submissions/eb4f3f12-79a2-44fe-9504-6c8d35d1137e

import Mathlib
import Definitions.hex_b9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Weights
import Definitions.hex_08.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineModel
import Definitions.hex_42.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineMu
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_11.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices_InstFintypeFlIdx
import Definitions.hex_89.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsDimX
import Definitions.hex_08.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsZhangLowerX
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Theorems.hex_47.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projLineComponentSetting_La_f4243c3bd65b
import Theorems.hex_dc.hex_03.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_meanU_line_3d1285398c82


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
variable {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Line
theorem _root_.solution : CuspMean 1 (projLineComponentSetting II hII) := by
  intro _ _ B hB
  have hB1 : (1 : ℝ) ≤ B := by
    have : 1 ≤ B := le_trans (by norm_num [lineData, ComponentData.f]) hB
    exact_mod_cast this
  rw [projLineComponentSetting_La]
  have h0 : meanU (projLineComponentSetting II hII).H (projLineComponentSetting II hII).Cd = 0 := meanU_line
  rw [h0]
  have hf : ((lineData II hII).f : ℝ) = 1 := by norm_num [ComponentData.f]
  have hj : ((lineData II hII).j' : ℝ) = 1 := by norm_num [ComponentData.j', lineData]
  rw [hf, hj]
  have := Real.log_nonneg hB1
  linarith
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
