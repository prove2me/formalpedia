-- Prove2me | solution 1 for LateralTheory.E.E8.ExciseCut.LeafConeZero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:58.653195+00:00
-- url     : https://prove2.me/submissions/5f40a385-77d7-421b-977e-965af8530d4f

import Definitions.hex_68.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_LeafExciseCut
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
import Theorems.hex_83.hex_63.Thm_LateralTheory_E_E8_ExciseCut_ConeZeroPf_tri_zero
import Theorems.hex_ca.hex_eb.Thm_P2M_LateralTheory_E_E8_ExciseCut_ConeZeroPf_hb__7bc740e4efc4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC Pretriangulated
open LateralTheory.E.E8.ExciseCut.ConeZeroPf
namespace LateralTheory.E.E8.ExciseCut
theorem _root_.solution : LateralTheory.E.E8.ExciseCut.LeafConeZero := by
  intro R _ K L φ F hb n
  refine ⟨fun x y => ?_⟩
  apply (CohomologyClass.toHom_bijective _ _ _).1
  have hz := fun x : HK R (mappingCone φ) F n =>
    tri_zero (mappingCone.triangleh φ) (HomotopyCategory.mappingCone_triangleh_distinguished φ)
      (fun n => (HomotopyCategory.quotient (Shv R) (ComplexShape.up ℤ)).obj ((res R F)⟦n⟧))
      (shIso R (res R F)) (hb' R φ F hb) n (CohomologyClass.toHom x)
  exact (hz x).trans (hz y).symm
end LateralTheory.E.E8.ExciseCut
