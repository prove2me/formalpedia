-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_coeffB__B_zpow_mul_a6603f258d7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:59:54.200595+00:00
-- url     : https://prove2.me/submissions/894780f4-18bb-470a-bcb5-89847fa6dd10

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm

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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (i : ℤ) (x : Γ) :
    T.coeffB (T.πB ^ i * algebraMap Γ T.B x) = fun k => T.zcoeff x (k - i) := by
  set N := (-i).toNat
  set M := i.toNat
  have hNM : i + (N : ℤ) = M := by have := Int.toNat_sub_toNat_neg i; omega
  have h : T.πB ^ i * algebraMap Γ T.B x * algebraMap Γ T.B T.π ^ N =
      algebraMap Γ T.B (T.π ^ M * x) := by
    rw [map_mul, map_pow, mul_right_comm, ← zpow_natCast, ← zpow_add₀ T.πB_ne_zero, hNM,
      zpow_natCast]
  rw [T.coeffB_eq h]
  funext k
  have := T.zcoeff_π_pow_mul M x (k - i)
  rw [show k - i + (M : ℤ) = k + (N : ℤ) by omega] at this
  exact this
end GroundTheory.PAdicHodge.TeichLift
