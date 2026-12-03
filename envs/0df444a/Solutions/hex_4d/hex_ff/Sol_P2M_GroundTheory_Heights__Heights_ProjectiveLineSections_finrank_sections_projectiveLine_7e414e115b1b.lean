-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_finrank_sections_projectiveLine_7e414e115b1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:08.364157+00:00
-- url     : https://prove2.me/submissions/51d19032-8b00-4fbf-97d6-67dc5a03d3ac

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh Matrix
open ProjScheme SectionsLatticeFS
noncomputable section
open GroundTheory.Heights₂.Heights.ProjectiveLineSections
namespace GroundTheory.Heights₂.Heights.ProjectiveLineSections
theorem _root_.solution (hb : MonomialBasis.Statement.{0}) (n : ℕ) :
    Module.finrank (𝓞 ℚ) ((self (𝓞 ℚ) 1).H0 (twistN (𝓞 ℚ) 1 n)) = n + 1 := by
  rw [Module.finrank_eq_card_basis (monoBasis hb n), Fintype.card_fin]
end GroundTheory.Heights₂.Heights.ProjectiveLineSections
