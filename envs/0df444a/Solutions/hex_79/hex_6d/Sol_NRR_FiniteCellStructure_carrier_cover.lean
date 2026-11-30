-- Prove2me | solution 1 for NRR.FiniteCellStructure.carrier_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:43:53.102851+00:00
-- url     : https://prove2.me/submissions/cdf659ea-6f5c-4639-ac8e-94080bdec03f

import Mathlib
import Definitions.hex_ae.hex_3e.Def_NRR_PrimeModel
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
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
open scoped BigOperators
open NRR.FiniteCellStructure
variable {X : Type*} [TopologicalSpace X]
namespace NRR.FiniteCellStructure
theorem _root_.solution (P : FiniteCellStructure X) :
    ⋃ c : P.Cell, P.carrier c = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨c, w, rfl⟩ := P.cover x
    exact Set.mem_iUnion.2 ⟨c, ⟨w, rfl⟩⟩
end NRR.FiniteCellStructure
