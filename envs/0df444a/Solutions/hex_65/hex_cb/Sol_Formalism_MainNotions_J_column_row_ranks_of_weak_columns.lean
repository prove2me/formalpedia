-- Prove2me | solution 1 for Formalism.MainNotions.J.column_row_ranks_of_weak_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:54:06.260904+00:00
-- url     : https://prove2.me/submissions/fe25dd99-5f6c-4337-be64-c488e3f9e67b

import Mathlib
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_f0.hex_f2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLt
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Theorems.hex_f1.hex_45.Thm_Formalism_MainNotions_J_idxColTie_holds
import Theorems.hex_b4.hex_82.Thm_Formalism_MainNotions_J_idxRowTie_holds
import Theorems.hex_3a.hex_98.Thm_Formalism_MainNotions_J_colHyp_of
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
open NumberField Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (Lv : LevelData D) (h4 : StandardLattice.Conclusion4f D Lv) (h2 : StandardLattice.VolumeEqMass₂ D)
    (hD : StandardLattice.FactDstar D) (hc : ColHyp0 D) : LocalBesselAndTopKernel.FamilyMidVolume D :=
  column_row_ranks D Lv h4 h2 hD (colHyp_of D hc) (idxColTie_holds D) (idxRowTie_holds D)
end Formalism.MainNotions.J
