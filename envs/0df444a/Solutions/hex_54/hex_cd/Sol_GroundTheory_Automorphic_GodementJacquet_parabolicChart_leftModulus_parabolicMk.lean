-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.parabolicChart_leftModulus_parabolicMk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:43:45.693171+00:00
-- url     : https://prove2.me/submissions/79ad94b0-4416-4160-b1aa-af8f1971bc6a

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_92.hex_2e.Def_GroundTheory_AutomorphicForms_Measures
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Theorems.hex_7f.hex_8c.Thm_GroundTheory_Automorphic_GodementJacquet_parabolicChart_leftModulus_of_mem
import Theorems.hex_be.hex_b8.Thm_GroundTheory_Automorphic_Parabolic_leviProj_inv_mul_mem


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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Measure Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α]
variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
variable {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (m : levi F n β) (u : UnipotentIndex n β → F) :
    (parabolicChart F n β).leftModulus (parabolicMk β m u) =
      (parabolicChart F n β).leftModulus (leviIncl m) := by
  have h := leviProj_inv_mul_mem (parabolicMk β m u)
  rw [leviProj_parabolicMk] at h
  have e : parabolicMk β m u = leviIncl m * ((leviIncl m)⁻¹ * parabolicMk β m u) := by group
  rw [e, LinearChart.leftModulus_mul, parabolicChart_leftModulus_of_mem h, mul_one]
end GroundTheory.Automorphic.GodementJacquet
