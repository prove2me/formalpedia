-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.kernelAdm_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:47.913982+00:00
-- url     : https://prove2.me/submissions/016a9518-0f8e-4a08-8555-93df88e10880

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_0e.hex_f7.Thm_Formalism_MainNotions_OrbitPlaces_kform_of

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
theorem _root_.solution {X : Inst D L} {K : Consts} {Dx : DivX D} {T : TwForms D} {E : Ent D} {V : Vals D Dx T} {ce : ErrC} {sp C6 C : ℝ}
    (hA : AdmV D L X K Dx T E V ce sp C6 C) : admitted D L X K Dx T E ce sp C6 C :=
  ⟨kform_of E Dx T V hA.1 hA.2.1 hA.2.2.1, hA.2.2.2⟩
end Formalism.MainNotions.OrbitPlaces
