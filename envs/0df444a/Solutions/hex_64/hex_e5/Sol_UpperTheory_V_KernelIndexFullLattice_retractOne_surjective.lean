-- Prove2me | solution 1 for UpperTheory.V.KernelIndexFullLattice.retractOne_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:36:01.863773+00:00
-- url     : https://prove2.me/submissions/1536d65b-4cd8-4c5d-80be-ee9b13c39846

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_48.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_Assemble
import Theorems.hex_0b.hex_c4.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory UpperTheory.V UpperTheory.V.KernelIndexFullLattice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]
namespace UpperTheory.V.KernelIndexFullLattice
theorem _root_.solution : Function.Surjective (retractOne : GA E a → G1 E a) :=
  fun x => ⟨x, retractOne_coe x⟩
end UpperTheory.V.KernelIndexFullLattice
