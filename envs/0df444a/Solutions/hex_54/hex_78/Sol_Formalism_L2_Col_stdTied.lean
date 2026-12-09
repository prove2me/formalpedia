-- Prove2me | solution 1 for Formalism.L2.Col.stdTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:38:43.560893+00:00
-- url     : https://prove2.me/submissions/31981db2-80dc-4019-9462-227e077d0e56

import Definitions.hex_c7.hex_2e.Def_Formalism_LocalToGlobal_Columns_ExistsPlaceOverFirstPrime
import Definitions.hex_e8.hex_3f.Def_Formalism_LocalToGlobal_Columns_TiedGlPl
import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)
namespace Formalism.L2.Col
theorem _root_.solution (hS : SpStd d.toColBase) : CH.StdTied (d.colRec a) :=
  ⟨fun i hi => ⟨(d.sp.X i).frame, hS.X_on i hi, hS.selfDual_span_frame_X i hi⟩, ⟨d.sp.X'.frame, hS.P_on, hS.selfDual_span_frame_auxiliary⟩⟩
end Formalism.L2.Col
