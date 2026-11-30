-- Prove2me | solution 1 for PositivityTheory.RgJS.BetaGeneratingBounds.KL_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:47:48.410846+00:00
-- url     : https://prove2.me/submissions/d7f87fc2-538f-4d08-ad7f-5605ce2bc197

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_StaircaseDeterminants_AlternatingJacobiTrudiOfRelation
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
import Definitions.hex_3a.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_CauchyBinet
import Definitions.hex_89.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_BetaGenerators_BetaGeneratingOfSumBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.BetaGeneratingBounds
variable {m k : ℕ}
namespace PositivityTheory.RgJS.BetaGeneratingBounds
theorem _root_.solution : Monotone (KL k) := by
  intro L L' h l hl
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun t => ?_, fun t => by have := h2 t; omega⟩
  have := Finset.mem_range.1 (Fintype.mem_piFinset.1 h1 t)
  exact Finset.mem_range.2 (by omega)
end PositivityTheory.RgJS.BetaGeneratingBounds
