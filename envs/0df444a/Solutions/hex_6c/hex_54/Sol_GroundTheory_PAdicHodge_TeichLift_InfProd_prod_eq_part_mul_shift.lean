-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.InfProd.prod_eq_part_mul_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:44:55.947591+00:00
-- url     : https://prove2.me/submissions/376933f0-98c2-4def-ac5e-bd1ef76d0a77

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Theorems.hex_4c.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_tendsto_part
import Theorems.hex_84.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_part_add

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
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
open GroundTheory.PAdicHodge.TeichLift.InfProd
variable {T} (F : T.InfProd ρ0)
namespace GroundTheory.PAdicHodge.TeichLift.InfProd
theorem _root_.solution (k : ℕ) : F.prod = F.part k * (F.shift k).prod := by
  have h1 : Tendsto (fun n => F.part (k + n)) atTop (𝓝 F.prod) :=
    F.tendsto_part.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
      fun n => ⟨n, by omega⟩)
  have h2 : Tendsto (fun n => F.part k * (F.shift k).part n) atTop
      (𝓝 (F.part k * (F.shift k).prod)) := tendsto_const_nhds.mul (F.shift k).tendsto_part
  have e : (fun n => F.part (k + n)) = fun n => F.part k * (F.shift k).part n :=
    funext fun n => F.part_add k n
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2
end GroundTheory.PAdicHodge.TeichLift.InfProd
