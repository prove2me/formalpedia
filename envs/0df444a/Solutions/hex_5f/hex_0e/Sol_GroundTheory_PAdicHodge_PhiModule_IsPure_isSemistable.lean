-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.IsPure.isSemistable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:51:21.653043+00:00
-- url     : https://prove2.me/submissions/52efc1ed-5bbd-4e15-b0eb-c55ccf6b947c

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_c4.hex_35.Thm_GroundTheory_PAdicHodge_PhiModule_IsPure_isPhiModule
import Theorems.hex_30.hex_f6.Thm_GroundTheory_PAdicHodge_PhiModule_IsPure_deg_eq
import Theorems.hex_c3.hex_86.Thm_GroundTheory_PAdicHodge_PhiModule_IsPure_le_deg
import Theorems.hex_06.hex_af.Thm_GroundTheory_PAdicHodge_PhiModule_degSub_eq
import Theorems.hex_6e.hex_91.Thm_GroundTheory_PAdicHodge_PhiModule_IsEtale_isPhiModule
import Theorems.hex_7d.hex_c0.Thm_GroundTheory_PAdicHodge_PhiModule_deg_eq
import Theorems.hex_f8.hex_51.Thm_GroundTheory_PAdicHodge_PhiModule_finite_of_saturated
import Theorems.hex_cd.hex_0f.Thm_GroundTheory_PAdicHodge_PhiModule_free_of_saturated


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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M]
variable (F : FrobeniusLift K)
variable [Module.Free (Robba K) M] [Module.Finite (Robba K) M] {F}
namespace GroundTheory.PAdicHodge.PhiModule
namespace IsPure
theorem _root_.solution {Φ : M →ₛₗ[F.phi] M} {s : ℚ} (h : IsPure F Φ s) :
    IsSemistable F Φ := by
  refine ⟨h.isPhiModule, fun N hN _ => ?_⟩
  have := free_of_saturated N
  have := finite_of_saturated N
  rw [degSub_eq]
  have h1 := h.le_deg hN
  have h2 := h.deg_eq
  have hM : (0 : ℚ) ≤ finrank (Robba K) M := by positivity
  have key : (deg F.unitOrd Φ : ℚ) * finrank (Robba K) N ≤
      (deg F.unitOrd (restrict Φ N hN) : ℚ) * finrank (Robba K) M := by
    rw [h2]
    calc s * finrank (Robba K) M * finrank (Robba K) N
        = (s * finrank (Robba K) N) * finrank (Robba K) M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hM
  exact_mod_cast key
end IsPure
end GroundTheory.PAdicHodge.PhiModule
