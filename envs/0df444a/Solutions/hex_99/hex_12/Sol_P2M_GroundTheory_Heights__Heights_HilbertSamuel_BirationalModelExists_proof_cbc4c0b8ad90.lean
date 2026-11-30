-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_proof_cbc4c0b8ad90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:35:08.64913+00:00
-- url     : https://prove2.me/submissions/eac04a21-75d9-4a36-b0fd-7e5617ab4e76

import Mathlib
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Theorems.hex_97.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_mCoordIdeal_birPoint_209b22ddd412
import Theorems.hex_19.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_birational_birPoint_eb030bfc22ad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace BirationalModelExists
theorem _root_.solution : BirationalModelExists.Statement := by
  intro K _ ι _ P d hP
  obtain ⟨_, ⟨hprime, hhom, hrel⟩, _, _⟩ := hP
  choose c hc using hrel
  have := hprime
  exact ⟨BirationalModelExists.fnField P, inferInstance, BirationalModelExists.birPoint c hc,
    BirationalModelExists.mCoordIdeal_birPoint hhom c hc, BirationalModelExists.birational_birPoint c hc⟩
end BirationalModelExists
end GroundTheory.Heights₂.Heights.HilbertSamuel
