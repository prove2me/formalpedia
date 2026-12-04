-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_annEval_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:44:11.429719+00:00
-- url     : https://prove2.me/submissions/beb769b7-f9cb-4c6b-bf86-d8dcfdeada7b

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Theorems.hex_bc.hex_ae.Thm_GroundTheory_PAdicHodge_TeichLift_annEval_coeAnn
import Theorems.hex_f3.hex_2d.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Econ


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (w : T.UntiltField hξ) : ∃ e : T.Econ ρ0, T.annEval hξ hr (T.coeAnn e) = w := by
  obtain ⟨z, V, hV, -, -, hzV⟩ := T.exists_lift_value' hξ w
  have hc : algebraMap Γ T.B (T.teich z * V) ∈ T.Econ ρ0 := by
    rw [mem_Econ, coeffB_algebraMap]
    exact T.convergesAt_zcoeff_mul ρ0.2.1 ρ0.2.2 (T.convergesAt_teich z _)
      (T.convergesAt_of_mem_int hV ρ0.2.1 ρ0.2.2)
  refine ⟨⟨_, hc⟩, ?_⟩
  rw [annEval_coeAnn]
  show T.ptEvalB hξ (algebraMap Γ T.B (T.teich z * V)) = w
  rw [ptEvalB_algebraMap, T.ptE_teich_mul hξ z V
    (T.convergesAt_of_mem_int hV (T.ptRad_pos' hξ) (T.ptRad_lt_one' hξ)), hzV]
end GroundTheory.PAdicHodge.TeichLift
