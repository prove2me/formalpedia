-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.hasSum_integral_shell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:22:47.466571+00:00
-- url     : https://prove2.me/submissions/cb1b693f-ab32-4cb1-9170-a244b1ddfd4d

import Mathlib
import Definitions.hex_ef.hex_7d.Def_GroundTheory_AutomorphicForms_GL2_GJInducedCoeff
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Theorems.hex_3e.hex_3d.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_shell
import Theorems.hex_c4.hex_47.Thm_GroundTheory_Automorphic_GodementJacquet_pairwise_disjoint_shell
import Theorems.hex_69.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_iUnion_shell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure (GL (Fin n) F)) {H : GL (Fin n) F → ℂ}
    (hH : Integrable H μ) :
    HasSum (fun k : ℤ => ∫ g in {g : GL (Fin n) F | ordDet g = k}, H g ∂μ) (∫ g, H g ∂μ) := by
  have := hasSum_integral_iUnion (μ := μ) (f := H) measurableSet_shell pairwise_disjoint_shell
    (by rw [iUnion_shell]; exact hH.integrableOn)
  rwa [iUnion_shell, Measure.restrict_univ] at this
end GroundTheory.Automorphic.GodementJacquet
