-- Prove2me | solution 2 for GroundTheory.PAdicHodge.DMTeich.surjective_of_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:02:50.658404+00:00
-- url     : https://prove2.me/submissions/f505ba2a-645d-4d3e-9116-5fcfaaa56401

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_64.hex_dc.Thm_GroundTheory_PAdicHodge_DMTeich_exists_limit
import Theorems.hex_b6.hex_e7.Thm_GroundTheory_PAdicHodge_DMTeich_eq_zero_of_forall_mem
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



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
variable {ι : Type*}
variable (U)
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution (G : (ι → Γ) →+ (ι → Γ))
    (hG : ∀ x, G (U.ϖ0 • x) = U.ϖ0 • G x)
    (hmod : ∀ z, ∃ x y, z = G x + U.ϖ0 • y) : Function.Surjective G := by
  choose X Y hXY using hmod
  have hGpow : ∀ n x, G (U.ϖ0 ^ n • x) = U.ϖ0 ^ n • G x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ', mul_smul, hG, ih, mul_smul]
  intro z
  let zs : ℕ → (ι → Γ) := fun n => Nat.rec z (fun _ w => Y w) n
  let s : ℕ → (ι → Γ) := fun n => ∑ j ∈ range n, U.ϖ0 ^ j • X (zs j)
  have hA : ∀ n, z - G (s n) = U.ϖ0 ^ n • zs n := by
    intro n
    induction n with
    | zero => simp [s, zs]
    | succ n ih =>
      have e1 : s (n + 1) = s n + U.ϖ0 ^ n • X (zs n) := Finset.sum_range_succ _ _
      have e2 : zs (n + 1) = Y (zs n) := rfl
      have h' : zs n - G (X (zs n)) = U.ϖ0 • Y (zs n) := by
        rw [sub_eq_iff_eq_add']
        exact hXY (zs n)
      rw [e1, map_add, hGpow, ← sub_sub, ih, ← smul_sub, h', smul_smul, ← pow_succ, e2]
  have hstep : ∀ i n, s (n + 1) i - s n i ∈ Ideal.span {U.ϖ0 ^ n} := by
    intro i n
    have e1 : s (n + 1) = s n + U.ϖ0 ^ n • X (zs n) := Finset.sum_range_succ _ _
    rw [e1, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  choose y hy using fun i => exists_limit U (fun n => s n i) (hstep i)
  choose u hu using fun n i => Ideal.mem_span_singleton'.mp (hy i n)
  refine ⟨y, ?_⟩
  have hys : ∀ n, y - s n = U.ϖ0 ^ n • (fun i => u n i) := by
    intro n
    funext i
    simp [← hu n i, mul_comm]
  funext i
  symm
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_mem U
  intro n
  have : z - G y = U.ϖ0 ^ n • (zs n - G (fun i => u n i)) := by
    rw [show y = s n + (y - s n) by abel, map_add, ← sub_sub, hA, hys, hGpow, smul_sub]
  rw [← Pi.sub_apply, this, Pi.smul_apply, smul_eq_mul]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
end GroundTheory.PAdicHodge.DMTeich
