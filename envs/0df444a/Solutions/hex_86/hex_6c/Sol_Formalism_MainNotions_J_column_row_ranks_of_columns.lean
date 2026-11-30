-- Prove2me | solution 1 for Formalism.MainNotions.J.column_row_ranks_of_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:35:57.618333+00:00
-- url     : https://prove2.me/submissions/98b40442-85ee-4edf-a6ef-92095bd6bb1c

import Mathlib
import Definitions.hex_fc.hex_86.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLp
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Theorems.hex_c3.hex_14.Thm_Formalism_MainNotions_J_idxColTie_of
import Theorems.hex_08.hex_90.Thm_Formalism_MainNotions_J_idxRowTie_of
import Theorems.hex_d4.hex_ab.Thm_Formalism_MainNotions_J_column_row_ranks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Finset NumberField IsDedekindDomain Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (Lv : LevelData D) (h4 : StandardLattice.Conclusion4f D Lv) (h2 : StandardLattice.VolumeEqMass₂ D)
    (hD : StandardLattice.FactDstar D) (hc : ColHyp D) : LocalBesselAndTopKernel.FamilyMidVolume D :=
  column_row_ranks D Lv h4 h2 hD hc (idxColTie_of D hc.2.1) (idxRowTie_of D hc.2.1)
end Formalism.MainNotions.J
