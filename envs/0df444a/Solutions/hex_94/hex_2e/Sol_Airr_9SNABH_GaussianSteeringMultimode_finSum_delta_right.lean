-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.finSum_delta_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:24:25.157774+00:00
-- url     : https://prove2.me/submissions/3192cc97-fe4d-4813-ae8c-8f0c611694c6

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_52.hex_d4.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_zero
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_23.hex_e9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_zero_add
import Theorems.hex_c0.hex_af.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_congr
import Theorems.hex_81.hex_0c.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_zero

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution : ∀ {n : Nat} (j : Fin n) (f : Fin n → RatQ),
    finSum n (fun i => if i = j then f i else 0) ≈ f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
      simp only [finSum]
      by_cases hj : j.val = n
      · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
        have hzero : finSum n (fun i : Fin n => if i.castSucc = j then f i.castSucc else 0) ≈ 0 := by
          refine RatQ.equiv_trans (finSum_congr (fun i => ?_)) (finSum_zero n)
          have hne : i.castSucc ≠ j := by
            intro h
            have := congrArg Fin.val h
            simp only [Fin.val_castSucc, hj] at this
            exact Nat.ne_of_lt i.isLt this
          simp [hne, RatQ.equiv_refl]
        have hlast : (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j then f ⟨n, Nat.lt_succ_self n⟩ else 0) ≈ f j := by
          rw [hj_eq]; simp [RatQ.equiv_refl]
        exact RatQ.equiv_trans (RatQ.add_congr hzero hlast) (RatQ.zero_add (f j))
      · have hlt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
        let j' : Fin n := ⟨j.val, hlt⟩
        have hj_eq : j'.castSucc = j := Fin.ext rfl
        have hhead : finSum n (fun i : Fin n => if i.castSucc = j then f i.castSucc else 0) ≈ f j := by
          have hc : ∀ i : Fin n,
              (if i.castSucc = j then f i.castSucc else 0) ≈ (if i = j' then f i.castSucc else 0) := by
            intro i
            by_cases hi : i = j'
            · subst hi; simp [hj_eq, RatQ.equiv_refl]
            · have hne : i.castSucc ≠ j := by
                intro h; apply hi; exact Fin.ext (by simpa [j'] using congrArg Fin.val h)
              simp [hi, hne, RatQ.equiv_refl]
          have h1 := finSum_congr hc
          have h2 := solution j' (fun i => f i.castSucc)
          rw [hj_eq] at h2
          exact RatQ.equiv_trans h1 h2
        have hlast : (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j then f ⟨n, Nat.lt_succ_self n⟩ else 0) ≈ 0 := by
          have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
            intro h; exact hj (congrArg Fin.val h).symm
          simp [hne, RatQ.equiv_refl]
        exact RatQ.equiv_trans (RatQ.add_congr hhead hlast) (RatQ.add_zero (f j))
