-- Prove2me | solution 1 for Ning2026AFK.weighted_units_zeroSumFree
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:42:45.320376+00:00
-- url     : https://prove2.me/submissions/7370d404-979b-402b-a32c-d28106105041

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib
open Ning2026AFK
theorem solution (k r : Nat) (u : Fin r → (ZMod k)ˣ) :
    ZeroSumFree (fun p : Fin r × Fin (k - 1) => (Pi.single p.1 ((u p.1 : ZMod k)) : Fin r → ZMod k)) := by
  classical
  intro T hT h
  obtain ⟨p, hp⟩ := hT
  have h2 := congrFun h p.1
  simp only [Finset.sum_apply, Pi.zero_apply, Pi.single_apply] at h2
  have h3 : ∑ q ∈ T, (if p.1 = q.1 then ((u p.1 : ZMod k)) else 0) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h2
    by_cases hq : p.1 = q.1
    · rw [if_pos hq, if_pos hq, hq]
    · simp [hq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : ((T.filter (fun q => p.1 = q.1)).card : ZMod k) = 0 := by
    exact (Units.mul_left_eq_zero (u p.1)).mp h3
  rw [ZMod.natCast_eq_zero_iff] at h4
  have hpos : 0 < (T.filter (fun q => p.1 = q.1)).card :=
    Finset.card_pos.mpr ⟨p, by simp [hp]⟩
  have hle : (T.filter (fun q => p.1 = q.1)).card ≤ k - 1 := by
    have : (T.filter (fun q => p.1 = q.1)).card ≤ (Finset.univ : Finset (Fin (k-1))).card := by
      refine Finset.card_le_card_of_injOn (fun q => q.2) (fun q hq => Finset.mem_univ _) ?_
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      exact Prod.ext (ha.2.symm.trans hb.2) hab
    simpa using this
  have := Nat.le_of_dvd hpos h4
  omega
