-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___1eb3e8d9f578
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:49.043417+00:00
-- url     : https://prove2.me/submissions/ba823b8b-36ac-4dee-9388-1929cab990a8

import Mathlib
import Definitions.hex_e4.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContinuousQuad
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
import Definitions.hex_a7.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionUnipotentInvariant
import Definitions.hex_ac.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_ContinuousWeightFactor
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Metric Set Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Holtb
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.HSt.HolTPf
variable {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.Holtb
theorem _root_.solution : Continuous fun M : M2 n => M.toBlocks₂₁ :=
  continuous_pi fun i => continuous_pi fun j => (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inr i))
end PositivityTheory.SiegelWeilFormula.Holtb
