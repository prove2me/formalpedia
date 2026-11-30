-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.admitted_iff_cover_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:52.170372+00:00
-- url     : https://prove2.me/submissions/dd5a2604-ba17-4c69-9ff9-bdb516b6de90

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Theorems.hex_05.hex_d7.Thm_Formalism_MainNotions_LeviCoordinates_cover_radius_of_admitted
import Theorems.hex_56.hex_54.Thm_Formalism_MainNotions_LeviCoordinates_admitted_of_cover_radius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) : adm5 D ↔ Formalism.HermitianLatticeCounting.S7.CoveringRadius2 :=
  ⟨cover_radius_of_admitted D, admitted_of_cover_radius D⟩
end Formalism.MainNotions.LeviCoordinates
