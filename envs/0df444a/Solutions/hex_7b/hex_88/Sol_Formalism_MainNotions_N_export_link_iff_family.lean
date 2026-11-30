-- Prove2me | solution 1 for Formalism.MainNotions.N.export_link_iff_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:36:16.367999+00:00
-- url     : https://prove2.me/submissions/98e4f3d2-d2e3-4e53-b46e-8afa0fc85bc6

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_05.hex_0c.Thm_Formalism_MainNotions_N_export_link_of_family

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : LinkN Fm ↔ Formalism.MainNotions.TwistedPlaces.OrbitValuationBound Fm := by
  refine ⟨fun h => ?_, export_link_of_family Fm⟩
  obtain ⟨C, x0, hx⟩ := h
  refine ⟨C, x0, fun x hx0 i => ?_⟩
  have hp := hx x hx0 i
  unfold TwistedPlaces.aux₃
  exact fun hsha hS j hj => hp hsha j hj hS
end Formalism.MainNotions.N
