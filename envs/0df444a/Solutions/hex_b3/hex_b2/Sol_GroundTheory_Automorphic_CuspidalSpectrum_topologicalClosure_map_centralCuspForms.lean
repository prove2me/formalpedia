-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.topologicalClosure_map_centralCuspForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:59:00.741869+00:00
-- url     : https://prove2.me/submissions/0e76db2a-6617-49b6-bd6a-7ebf1e9c9e2d

import Mathlib
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_cuspForm_mem_of_ne_bot
import Theorems.hex_0b.hex_bb.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_orthogonal
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution :
    ((centralCuspForms K n).map (cuspVecL μ)).topologicalClosure = ⊤ := by
  set Y := ((centralCuspForms K n).map (cuspVecL μ)).topologicalClosure
  have hYc : IsClosed (Y : Set (CuspL2 μ)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace Y := hYc.completeSpace_coe
  have hY : (cuspRepT μ).IsInvariant Y :=
    isInvariant_topologicalClosure_map μ le_rfl (fun X φ hφ => ρ_mem_centralCuspForms X hφ)
      (fun k φ hφ => σ_mem_centralCuspForms k hφ) (fun g φ hφ => finRepCusp_mem_centralCuspForms g hφ)
  rw [← Submodule.orthogonal_eq_bot_iff]
  by_contra h0
  obtain ⟨φ, hφ, hφ0, hφY⟩ := exists_cuspForm_mem_of_ne_bot μ (Submodule.isClosed_orthogonal Y)
    hY.orthogonal h0
  have hmem : cuspVecL μ φ ∈ Y := Submodule.le_topologicalClosure _ ⟨φ, hφ, rfl⟩
  have h1 := Submodule.inner_right_of_mem_orthogonal hmem hφY
  rw [inner_self_eq_zero] at h1
  exact hφ0 (eq_zero_of_cuspVecL_eq_zero hφ h1)
end GroundTheory.Automorphic.CuspidalSpectrum
