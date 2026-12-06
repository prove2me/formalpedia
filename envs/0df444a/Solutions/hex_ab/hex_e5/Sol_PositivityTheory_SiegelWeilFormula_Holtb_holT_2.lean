-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.Holtb.holT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:16:12.276854+00:00
-- url     : https://prove2.me/submissions/b0c47810-714b-4f59-a8e9-c0cfb6489fb4

import Mathlib
import Definitions.hex_2c.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicTranslationLevi
import Definitions.hex_22.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_IntHol
import Definitions.hex_ac.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_ContinuousWeightFactor
import Definitions.hex_e7.hex_f7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_HolomorphicAverageUniform
import Theorems.hex_03.hex_f2.Thm_PositivityTheory_SiegelWeilFormula_Holtb_holomorphic_average_uniform
import Theorems.hex_06.hex_f7.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_holomorphic_translation_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Metric Set Filter Topology MeasureTheory
open scoped ComplexOrder
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Holtb
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.HSt.HolTPf
namespace PositivityTheory.SiegelWeilFormula.Holtb
theorem _root_.solution : HolT := ⟨holomorphic_translation_levi, holomorphic_average_uniform⟩
end PositivityTheory.SiegelWeilFormula.Holtb
