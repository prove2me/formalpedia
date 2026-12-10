-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.finSum_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:22:54.976473+00:00
-- url     : https://prove2.me/submissions/903300aa-080c-4e2d-a428-82a8109d76f7

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_d0.hex_48.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_assoc
import Theorems.hex_fd.hex_1f.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_comm
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_52.hex_d4.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_zero
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl
import Theorems.hex_d0.hex_d7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_symm
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution : ∀ (n : Nat) (f g : Fin n → RatQ),
    finSum n (fun i => f i + g i) ≈ finSum n f + finSum n g
  | 0, _, _ => RatQ.equiv_symm (RatQ.add_zero 0)
  | n + 1, f, g => by
      simp only [finSum]
      have ih := solution n (fun i => f i.castSucc) (fun i => g i.castSucc)
      have h1 := RatQ.add_congr ih (RatQ.equiv_refl (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩))
      let sf := finSum n (fun i => f i.castSucc)
      let sg := finSum n (fun i => g i.castSucc)
      let fn := f ⟨n, Nat.lt_succ_self n⟩
      let gn := g ⟨n, Nat.lt_succ_self n⟩
      refine RatQ.equiv_trans h1 ?_
      refine RatQ.equiv_trans (RatQ.add_assoc sf sg (fn + gn)) ?_
      refine RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl sf) (RatQ.equiv_symm (RatQ.add_assoc sg fn gn))) ?_
      refine RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl sf) (RatQ.add_congr (RatQ.add_comm sg fn) (RatQ.equiv_refl gn))) ?_
      refine RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl sf) (RatQ.add_assoc fn sg gn)) ?_
      exact RatQ.equiv_symm (RatQ.add_assoc sf fn (sg + gn))
