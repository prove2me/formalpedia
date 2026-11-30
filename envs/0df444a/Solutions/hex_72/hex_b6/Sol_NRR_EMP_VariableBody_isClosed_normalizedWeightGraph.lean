-- Prove2me | solution 1 for NRR.EMP.VariableBody.isClosed_normalizedWeightGraph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:41:51.900831+00:00
-- url     : https://prove2.me/submissions/97c69708-1057-4f80-91f2-50ef4236b645

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
import Theorems.hex_e9.hex_8a.Thm_NRR_EMP_VariableBody_isClosed_isNormalizedEqualAreaWeight

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    {X : Type*} [TopologicalSpace X]
    (sites : C(X, Config n)) (hA : 0 < A) :
    IsClosed (NormalizedWeightGraph (K := K) (A := A) sites hA) := by
  have hmap :
      Continuous fun z : (BodySpace K A × X) × (Fin n → ℝ) =>
        ((z.1.1, sites z.1.2, z.2) : BodySpace K A × Config n × (Fin n → ℝ)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((sites.continuous.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  exact (isClosed_isNormalizedEqualAreaWeight hA).preimage hmap
end NRR.EMP.VariableBody
