-- Prove2me | solution 1 for GlobalTheory.MeasTupleEq.myTied_of_measTupleTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:14:02.32013+00:00
-- url     : https://prove2.me/submissions/a0e27187-bad9-49c4-8563-f227589d526b

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
import Theorems.hex_b4.hex_16.Thm_GlobalTheory_MeasTupleEq_measTupleTied_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedMeasureTuples Formalism.UG.P
open GlobalTheory GlobalTheory.MeasTupleEq
variable {D : D7} {X : ThetaX D}
namespace GlobalTheory.MeasTupleEq
theorem _root_.solution {T : ThetaTied D X} {Z : DivX D} (h : MeasTupleTied T Z) : ThetaDivisorCompatibility X Z :=
  ((measTupleTied_iff T Z).1 h).2.2
end GlobalTheory.MeasTupleEq
