-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.stmtV_of_stmt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:36:25.201902+00:00
-- url     : https://prove2.me/submissions/c850aabc-fa9e-4ced-84b0-18b9c6f6415b

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_bf.hex_01.Thm_Formalism_MainNotions_OrbitPlaces_kernelAdm_of_values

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
theorem _root_.solution {X : Inst D L} {K : Consts} {Dx : DivX D} {C6 C : ℝ} (h : Stmt D L X K Dx C6 C) : LiftBoundsWithValues D L X K Dx C6 C :=
  fun T E _ lev Xe ce sp hsp hA => ⟨(kernelAdm_of_values hA).1, h T E lev Xe ce sp hsp (kernelAdm_of_values hA)⟩
end Formalism.MainNotions.OrbitPlaces
