-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.continuous_inducedChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:38:36.235999+00:00
-- url     : https://prove2.me/submissions/bbbe8c51-0b15-49ba-8c7a-a7c675408573

import Mathlib
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Definitions.hex_6a.hex_3d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInduced
import Theorems.hex_c2.hex_b8.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_mul
import Theorems.hex_30.hex_9a.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_leviRatio
import Theorems.hex_ad.hex_6f.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_leviSqrtModular
import Theorems.hex_23.hex_01.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_monoidHom_of_eq_one
import Theorems.hex_8c.hex_93.Thm_GroundTheory_Automorphic_GodementJacquet_isOpen_leviIntegral
import Theorems.hex_b7.hex_6b.Thm_GroundTheory_Automorphic_GodementJacquet_leviAbsDet_of_mem_integralGL
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution : Continuous (inducedChar (F := F) β) := by
  have h3 : Continuous (leviAbsDetShift (F := F) β) := by
    refine continuous_monoidHom_of_eq_one _
      ⟨leviIntegral F n β, isOpen_leviIntegral (F := F)⟩ fun k hk => ?_
    show leviAbsDet β k ^ (((n : ℝ) - 1) / 2) = 1
    rw [leviAbsDet_of_mem_integralGL (Subgroup.mem_subgroupOf.1 hk), NNReal.one_rpow]
  exact (continuous_leviRatio.mul continuous_leviSqrtModular).mul h3
end GroundTheory.Automorphic.GodementJacquet
