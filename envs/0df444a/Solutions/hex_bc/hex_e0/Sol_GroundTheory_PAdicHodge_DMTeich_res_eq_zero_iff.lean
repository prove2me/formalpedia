-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.res_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:56:03.740234+00:00
-- url     : https://prove2.me/submissions/91290c48-645f-4c42-b60f-36fdc8335be7

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_e5.hex_b9.Thm_GroundTheory_PAdicHodge_DMTeich_FixedUnif_red_eq_zero_iff
import Theorems.hex_c5.hex_67.Thm_GroundTheory_PAdicHodge_DMTeich_res_algebraMap
import Theorems.hex_3f.hex_99.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_exists_eq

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution {a : T.B} (ha : IsInt U 0 a) : res U a = 0 ↔ IsInt U 1 a := by
  obtain ⟨x, rfl⟩ := ha.exists_eq
  rw [res_algebraMap, U.red_eq_zero_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [map_mul, algebraMap_ϖ0, zpow_one]⟩
  · rintro ⟨y, hy⟩
    rw [zpow_one, ← algebraMap_ϖ0, ← map_mul] at hy
    exact ⟨y, T.algebraMap_injective hy⟩
end GroundTheory.PAdicHodge.DMTeich
