-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.cLarge_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:35:30.096979+00:00
-- url     : https://prove2.me/submissions/4fa88a53-585a-45b5-8776-0f51a9c47217

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces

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
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution {K : Consts} {ce : ErrC} (h6 : ce.c6 = 12) (hd : ce.dig = 3) (h1 : K.dl1 = 5) (h2 : 0 ≤ K.dl2) :
    CLarge 11 1 K ce :=
  ⟨by norm_num, by rw [h6]; norm_num, by rw [h1]; norm_num, by rw [h1]; norm_num, h2, by rw [hd]; norm_num⟩
end Formalism.MainNotions.OrbitPlaces
