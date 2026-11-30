-- Prove2me | solution 1 for Formalism.MainNotions.CartierLocalBounds.local_admissible_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:30:02.805547+00:00
-- url     : https://prove2.me/submissions/a0709737-7bd6-41cb-bed2-461d5884307a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.CartierLocalBounds
open Formalism.BasicNotions
attribute [instance] LocD.instTt LocD.modTt
variable (D : Formalism.BasicNotions.D7) (X : DivX D) (Y : ModuliIntegralCharts.Prov D) (Lc : Loc D X Y)
namespace Formalism.MainNotions.CartierLocalBounds
theorem _root_.solution {D : Formalism.BasicNotions.D7} {X : DivX D} {Y : ModuliIntegralCharts.Prov D} {Lc : Loc D X Y} (hA : admitted D X Y Lc)
    (s : D.jet.Sit) (y : Lc.Pt s) : (Lc.loc s y).AdmLoc :=
  ⟨(hA.1 s y).1, (hA.1 s y).2, hA.2.1 s y, hA.2.2.1 s y, hA.2.2.2.2.1 s y, hA.2.2.2.2.2.1 s y⟩
end Formalism.MainNotions.CartierLocalBounds
