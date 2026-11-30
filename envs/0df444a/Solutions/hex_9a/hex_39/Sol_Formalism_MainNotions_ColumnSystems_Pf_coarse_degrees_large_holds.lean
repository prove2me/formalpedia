-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.coarse_degrees_large_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:22:10.898349+00:00
-- url     : https://prove2.me/submissions/6f173d43-2443-4126-9208-0ec9386e922e

import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Theorems.hex_f2.hex_05.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_degrees_large_of_std
import Theorems.hex_9c.hex_29.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_explicit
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
theorem _root_.solution : CoarseDegreesLargeBeyond :=
  TransportedAlt.of_explicit (fun _ => 1) (fun _ _ => 1) (fun Cc _ CE1 CE2 _ => T2 CE1 CE2 Cc 4)
    fun _ _ _ _ _ _ _ _ _ _ hCc hC0 _ h1 h2 _ _ _ _ _ _ _ _ _ t1 t2 t3 t4 t5 =>
      fun X _ hD hI hc j rz ry hd A hA =>
        coarse_degrees_large_of_std (std_of hCc hC0 h1 h2 (by norm_num : (1 : ℝ) ≤ 4) t1 t2 t3 t4 t5 hD hI hc) j rz ry hd A hA
end Formalism.MainNotions.ColumnSystems.Pf
