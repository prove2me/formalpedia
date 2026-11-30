-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.bottomPartner_involutive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:47:26.276477+00:00
-- url     : https://prove2.me/submissions/69d3aa37-b7eb-4d7d-8412-e8bf02a7d414

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_e9.hex_14.Thm_NRR_EMP_VariableBody_WeightBox_ext
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_54.hex_83.Thm_NRR_NiceMV_ext
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.EMP.VariableBody.WeightBox.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local ext] NRR.NiceMV.ext
attribute [local ext] SphereOddDegree.RP.hom_ext



set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution (hp : Nat.Prime p) :
    Function.Involutive (bottomPartner hp : Code p → Code p) := by
  intro z
  apply Code.ext
  · show (Equiv.swap (firstCutLeftLabel hp (bottomPartner hp z))
        (firstCutRightLabel hp (bottomPartner hp z))).trans
        (bottomPartner hp z).bottom = z.bottom
    rw [bottomPartner_leftLabel, bottomPartner_rightLabel]
    show (Equiv.swap (firstCutRightLabel hp z) (firstCutLeftLabel hp z)).trans
      ((Equiv.swap (firstCutLeftLabel hp z) (firstCutRightLabel hp z)).trans z.bottom)
        = z.bottom
    rw [Equiv.swap_comm (firstCutRightLabel hp z), ← Equiv.trans_assoc,
      Equiv.swap_swap, Equiv.refl_trans]
  · rfl
  · rfl
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
