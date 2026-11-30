-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittLift.surjective_of_mod_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:27.656536+00:00
-- url     : https://prove2.me/submissions/46455be4-a575-4271-877e-f1724b4dcd8f

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Theorems.hex_f5.hex_59.Thm_GroundTheory_PAdicHodge_WittLift_exists_limit
import Theorems.hex_05.hex_36.Thm_GroundTheory_PAdicHodge_WittLift_eq_zero_of_forall_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] [PerfectRing k p]
namespace GroundTheory.PAdicHodge.WittLift
theorem _root_.solution {ι : Type*} (T : (ι → 𝕎 k) →+ (ι → 𝕎 k))
    (hT : ∀ x, T ((p : 𝕎 k) • x) = (p : 𝕎 k) • T x)
    (hmod : ∀ z, ∃ x y, z = T x + (p : 𝕎 k) • y) : Function.Surjective T := by
  choose X Y hXY using hmod
  have hTpow : ∀ n x, T ((p : 𝕎 k) ^ n • x) = (p : 𝕎 k) ^ n • T x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ', mul_smul, hT, ih, mul_smul]
  intro z
  let zs : ℕ → (ι → 𝕎 k) := fun n => Nat.rec z (fun _ w => Y w) n
  let s : ℕ → (ι → 𝕎 k) := fun n => ∑ j ∈ range n, (p : 𝕎 k) ^ j • X (zs j)
  have hA : ∀ n, z - T (s n) = (p : 𝕎 k) ^ n • zs n := by
    intro n
    induction n with
    | zero => simp [s, zs]
    | succ n ih =>
      have e1 : s (n + 1) = s n + (p : 𝕎 k) ^ n • X (zs n) := Finset.sum_range_succ _ _
      have e2 : zs (n + 1) = Y (zs n) := rfl
      have h' : zs n - T (X (zs n)) = (p : 𝕎 k) • Y (zs n) := by
        rw [sub_eq_iff_eq_add']
        exact hXY (zs n)
      rw [e1, map_add, hTpow, ← sub_sub, ih, ← smul_sub, h', smul_smul, ← pow_succ, e2]
  have hstep : ∀ i n, s (n + 1) i - s n i ∈ Ideal.span {(p : 𝕎 k) ^ n} := by
    intro i n
    have e1 : s (n + 1) = s n + (p : 𝕎 k) ^ n • X (zs n) := Finset.sum_range_succ _ _
    rw [e1, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  choose L hL using fun i => exists_limit (fun n => s n i) (hstep i)
  choose u hu using fun n i => Ideal.mem_span_singleton'.mp (hL i n)
  refine ⟨L, ?_⟩
  have hLs : ∀ n, L - s n = (p : 𝕎 k) ^ n • (fun i => u n i) := by
    intro n
    funext i
    simp [← hu n i, mul_comm]
  funext i
  symm
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_mem
  intro n
  have : z - T L = (p : 𝕎 k) ^ n • (zs n - T (fun i => u n i)) := by
    rw [show L = s n + (L - s n) by abel, map_add, ← sub_sub, hA, hLs, hTpow, smul_sub]
  rw [← Pi.sub_apply, this, Pi.smul_apply, smul_eq_mul]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
end GroundTheory.PAdicHodge.WittLift
