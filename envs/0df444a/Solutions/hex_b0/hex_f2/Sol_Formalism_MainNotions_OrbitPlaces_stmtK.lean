-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.stmtK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:36:22.392694+00:00
-- url     : https://prove2.me/submissions/43748632-2e1d-4884-b1d7-5b13ebe69bb6

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_b6.hex_18.Thm_Formalism_MainNotions_OrbitPlaces_kform_of_ker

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
variable {Dx : DivX D} {T : TwForms D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (hν : NuRowOK D) (Ek : KerEnt D Dx T) (sp : ℝ) : KernelFormRational hν Ek sp := by
  intro hW hU hR hK hsp ep be sg
  exact kform_of_ker Ek (ofKer hν Ek ep be sg) (fun _ _ => rfl) rfl
    (fun u μ w i c c' B h => (hW _ _ _ _ _ B).1 h) hU hR hK hsp
end Formalism.MainNotions.OrbitPlaces
