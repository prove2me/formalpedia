-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_hyps_of_setting_aadb83795021
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:44:09.300148+00:00
-- url     : https://prove2.me/submissions/1dede685-0b0c-4cbb-ac42-2263c2160e56

import Mathlib
import Definitions.hex_a2.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ChartVel
import Definitions.hex_8a.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarSmooth
import Theorems.hex_b2.hex_62.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_hyps_of_setting_aedb5ca6dffa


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace NbarSmooth
theorem _root_.solution (X : ComponentSetting D O Lt) :
    ∃ t : ℝ, 0 < t ∧ X.M.atlas.Smooth (X.S.regWeight t) := by
  obtain ⟨t, -, ht, hs, -⟩ := NbarChartSemipos.hyps_of_setting X one_pos
  exact ⟨t, ht, hs⟩
end NbarSmooth
end GroundTheory.Heights₂.Heights.LowerBoundFree
