-- Prove2me | solution 1 for Formalism.MainNotions.N.delpNonneg_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:31.336136+00:00
-- url     : https://prove2.me/submissions/d2c4c519-38da-45d4-9e3c-a855b345a282

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_56.hex_d1.Thm_Formalism_MainNotions_N_drows_le_dall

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
theorem _root_.solution (D : D7) (h : 0 < D.what₂.Dall) : Rows.DelpNonneg D.what₂ := by
  have h1 := D.what₂.D_eq
  have h2 : (D.what₂.Drows : ℝ) ≤ D.what₂.Dall := by exact_mod_cast drows_le_dall D
  have h3 : (0 : ℝ) < D.what₂.Dall := by exact_mod_cast h
  unfold Rows.DelpNonneg
  by_contra hneg
  push Not at hneg
  nlinarith
end Formalism.MainNotions.N
