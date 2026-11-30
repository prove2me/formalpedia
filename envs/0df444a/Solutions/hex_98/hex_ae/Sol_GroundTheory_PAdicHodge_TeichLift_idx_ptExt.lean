-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.idx_ptExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:59.536638+00:00
-- url     : https://prove2.me/submissions/da5473df-1822-4856-ab0d-6fdee6423a66

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_a0.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_idx_zcoeff_prim
import Theorems.hex_16.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_ptExt_ne_zero
import Theorems.hex_d4.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_idx_coe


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
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
include hξ
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {σ : ℝ} (hσ : 0 < σ ∧ σ < ρ0) :
    T.lowIdx (T.ξExt ξ ρ0) σ = (if σ ≤ T.ptRad ξ then 0 else 1) ∧
      T.highIdx (T.ξExt ξ ρ0) σ = (if σ < T.ptRad ξ then 0 else 1) := by
  have h := T.idx_coe (b := ⟨algebraMap Γ T.B ξ, T.algebraMap_ξ_mem_Econ (ξ := ξ) ρ0⟩)
    (T.ptExt_ne_zero hξ) hσ
  rw [show ((⟨algebraMap Γ T.B ξ, T.algebraMap_ξ_mem_Econ (ξ := ξ) ρ0⟩ : T.Econ ρ0) :
    T.RobbaExt ρ0) = T.ξExt ξ ρ0 from rfl] at h
  rw [h.1, h.2]
  show lowIndex (T.coeffB (algebraMap Γ T.B ξ)) σ = _ ∧ highIndex (T.coeffB (algebraMap Γ T.B ξ)) σ = _
  rw [coeffB_algebraMap]
  exact T.idx_zcoeff_prim hξ hσ.1 (hσ.2.trans ρ0.2.2)
end GroundTheory.PAdicHodge.TeichLift
