-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:45:55.343657+00:00
-- url     : https://prove2.me/submissions/e65f965f-cec8-45c3-b77a-85dbef3d2018

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_53.hex_df.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_transfer
import Theorems.hex_9c.hex_29.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_explicit
import Theorems.hex_3c.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_mem
import Theorems.hex_e5.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_std_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) : RestFree D := by
  unfold RestFree
  refine TransportedAlt.of_explicit (fun _ => 1) (fun _ _ => 1) (fun Cc _ CE1 CE2 _ => T2 CE1 CE2 Cc 1) ?_
  intro C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc hCc hC0 _ h1 h2 _ _ _ _ _ _ _ _ _ t1 t2 t3 t4 t5 X aT' hD hI hI' hc
    j b hd hd'
  have h := std_of hCc hC0 h1 h2 le_rfl t1 t2 t3 t4 t5 hD hI hc
  constructor
  · exact kept_transfer le_rfl h j b _ _ (fun i => (hI'.2.1 _ (pos_mem X.TT j i).1).1) hd'
  · exact kept_transfer le_rfl h j b _ _ (fun i => (hI.2.1 _ (pos_mem X.TT j i).1).1) hd
end Formalism.MainNotions.ColumnSystems.Pf
