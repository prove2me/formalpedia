-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.isEllipticFunction_addDefect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T08:14:18.706502+00:00
-- url     : https://prove2.me/submissions/871a4b3e-af99-40cd-83d6-85fe5e5f4287

import Mathlib
import Definitions.hex_7b.hex_fa.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticFunctions
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
import Definitions.hex_e3.hex_d2.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticDegree
import Definitions.hex_db.hex_99.Def_GroundTheory_GlobalFields_ComplexMultiplication_Uniformization
import Definitions.hex_5f.hex_08.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationAddition
import Theorems.hex_8d.hex_2d.Thm_GroundTheory_Global_Elliptic_meromorphic_weierstrassP_comp_add
import Theorems.hex_76.hex_e9.Thm_GroundTheory_Global_Elliptic_isPeriodic_derivWeierstrassP
import Theorems.hex_8c.hex_3c.Thm_GroundTheory_Global_Elliptic_isPeriodic_weierstrassP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology Set
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L : PeriodPair}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (w : ℂ) : IsEllipticFunction L (addDefect L w) := by
  refine ⟨fun x ↦ ?_, fun z l hl ↦ ?_⟩
  · have h1 := meromorphic_weierstrassP_comp_add (L := L) w x
    have h2 := L.meromorphic_weierstrassP x
    have h3 := L.meromorphic_derivWeierstrassP x
    unfold addDefect chordSlope
    fun_prop
  · simp only [addDefect, chordSlope, add_right_comm z l w, isPeriodic_weierstrassP _ l hl,
      isPeriodic_derivWeierstrassP z l hl]
end GroundTheory.Global.Elliptic
