-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.vAdd_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:38:39.010651+00:00
-- url     : https://prove2.me/submissions/d9b26e79-2335-4f7b-955c-471e7325255d

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_87.hex_0e.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_mul
import Theorems.hex_83.hex_29.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_one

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
theorem _root_.solution (w : D.what₂.places.Pl) {a : D.what₂.LL} (ha : a ≠ 0) :
    vAdd (D.plEq w) a⁻¹ = - vAdd (D.plEq w) a := by
  have h := vAdd_mul w ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, vAdd_one] at h
  omega
end Formalism.MainNotions.OrbitPlaces
