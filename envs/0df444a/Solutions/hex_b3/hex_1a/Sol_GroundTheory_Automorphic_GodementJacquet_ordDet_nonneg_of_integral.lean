-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.ordDet_nonneg_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:31:39.924961+00:00
-- url     : https://prove2.me/submissions/bafea9ff-c3d2-4950-9b3f-297b94f9af10

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
import Theorems.hex_ed.hex_cb.Thm_GroundTheory_Automorphic_GodementJacquet_det_mem_integer
import Theorems.hex_1d.hex_28.Thm_GroundTheory_Automorphic_GodementJacquet_det_ne_zero
import Theorems.hex_01.hex_a1.Thm_GroundTheory_Automorphic_GodementJacquet_ord_nonneg_of_mem_integer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {g : GL (Fin n) F} (hg : ∀ i j, g i j ∈ 𝒪[F]) : 0 ≤ ordDet g :=
  ord_nonneg_of_mem_integer (det_mem_integer hg) (det_ne_zero g)
end GroundTheory.Automorphic.GodementJacquet
