-- Prove2me | solution 1 for GlobalTheory.T.nef_section_growth_le_intersection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:40:55.156743+00:00
-- url     : https://prove2.me/submissions/eb4ba345-4024-4bca-ab2b-17b2a64e5e31

import Mathlib
import Definitions.hex_f7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefSectionGrowthLeIntersection
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_df.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefSectionGrowthLeIntersectionStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_4e.hex_85.Thm_GlobalTheory_NefSectionGrowth_growth_h0_le_self_intersection
import Theorems.hex_2a.hex_42.Thm_GlobalTheory_ThetaRational_growth
import Theorems.hex_a5.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_growth
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.NefNumerics → ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (Δ : Y.Dv), Y.nef Δ → growth Y.dim (fun τ => Cardinal.toENat (Module.rank F (Y.H0 (τ • Δ)))) ≤ ENNReal.ofReal (Y.inter fun _ => Δ : ℝ) := by
  first | exact @GlobalTheory.NefSectionGrowth.growth_h0_le_self_intersection | exact GlobalTheory.NefSectionGrowth.growth_h0_le_self_intersection | (intros; apply GlobalTheory.NefSectionGrowth.growth_h0_le_self_intersection <;> assumption)
end _root_.GlobalTheory.T
