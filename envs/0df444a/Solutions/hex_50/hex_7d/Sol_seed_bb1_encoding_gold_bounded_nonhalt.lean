-- Prove2me | solution 1 for seed_bb1_encoding_gold_bounded_nonhalt
-- status  : ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T02:39:03.905989+00:00
-- url     : https://prove2.me/submissions/c3474c08-390a-4dc6-a255-05bf4844e618

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core

namespace SeedBB1

theorem initial_ahead (M : Machine) : ahead M initial := by
  exact ⟨rfl, fun _ _ => rfl⟩

end SeedBB1

namespace SeedBB1

theorem step_ahead (M : Machine) (h : M.onZero.stop = false)
    (c : Config) (hc : ahead M c) : ahead M (step M c) := by
  rcases hc with ⟨hh, hb⟩
  have hz : c.tape c.head = false := by
    apply hb
    split <;> omega
  simp only [step, hh, Bool.false_eq_true, if_false, hz]
  refine ⟨h, ?_⟩
  intro i hi
  by_cases hd : M.onZero.right = true
  · simp [hd] at hi
    have hne : i ≠ c.head := by omega
    simp only [hne, if_false]
    apply hb
    simp [hd]
    omega
  · have hf : M.onZero.right = false := by
      cases he : M.onZero.right <;> simp_all
    simp [hf] at hi
    have hne : i ≠ c.head := by omega
    simp only [hne, if_false]
    apply hb
    simp [hf]
    omega

end SeedBB1

namespace SeedBB1

theorem run_ahead (M : Machine) (h : M.onZero.stop = false)
    (k : Nat) : ahead M (run M k) := by
  induction k with
  | zero => exact initial_ahead M
  | succ k ih => exact step_ahead M h _ ih

end SeedBB1

namespace SeedBB1

theorem accepts_correct (M : Machine) :
    accepts M = true ↔ ∃ k : Nat, (run M k).halted = true := by
  constructor
  · intro h
    exact ⟨1, by simpa [run, step, initial, accepts] using h⟩
  · rintro ⟨k, hk⟩
    cases h : M.onZero.stop with
    | false =>
      have hh := (run_ahead M h k).1
      rw [hh] at hk
      contradiction
    | true => exact h

end SeedBB1

namespace SeedBB1

theorem encode_correct (b : Bool) : accepts (encode b) = b := rfl

end SeedBB1

namespace SeedGoldbachBB

theorem pair_correct (n : Nat) :
    pairExists n = true ↔ ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  unfold pairExists
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    exact ⟨p.val, q.val, hp, hq, he⟩
  · rintro ⟨p, q, hp, hq, he⟩
    exact ⟨⟨p, by omega⟩, ⟨q, by omega⟩, hp, hq, he⟩

end SeedGoldbachBB

namespace SeedBB1Progress

theorem goldbach_4_bounded (k : Nat) (hk : k < 25) :
    SeedGoldbachBB.pairExists (4*k+4) = true := by
  apply (SeedGoldbachBB.pair_correct _).mpr
  interval_cases k
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 97, by norm_num, by norm_num, by norm_num⟩

end SeedBB1Progress

namespace SeedBB1Progress

theorem goldbach_6_bounded (k : Nat) (hk : k < 25) :
    SeedGoldbachBB.pairExists (4*k+6) = true := by
  apply (SeedGoldbachBB.pair_correct _).mpr
  interval_cases k
  · exact ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 97, by norm_num, by norm_num, by norm_num⟩

end SeedBB1Progress

namespace SeedBB1Progress

theorem goldbach_even_through_102 (n : Nat) (hn : 4 ≤ n)
    (hmax : n ≤ 102) (he : Even n) :
    SeedGoldbachBB.pairExists n = true := by
  obtain ⟨a, ha⟩ := he
  by_cases hm : n % 4 = 0
  · have e : n = 4*(n/4-1)+4 := by omega
    calc
      SeedGoldbachBB.pairExists n = SeedGoldbachBB.pairExists (4*(n/4-1)+4) := congrArg SeedGoldbachBB.pairExists e
      _ = true := goldbach_4_bounded _ (by omega)
  · have e : n = 4*(n/4-1)+6 := by omega
    calc
      SeedGoldbachBB.pairExists n = SeedGoldbachBB.pairExists (4*(n/4-1)+6) := congrArg SeedGoldbachBB.pairExists e
      _ = true := goldbach_6_bounded _ (by omega)

end SeedBB1Progress

namespace SeedBB1Encoding

theorem stops_iff (b : Bool) : Stops b ↔ b = true := by
  unfold Stops
  rw [← SeedBB1.accepts_correct, SeedBB1.encode_correct]

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem nonstops_iff (b : Bool) : (¬ Stops (!b)) ↔ b = true := by
  rw [stops_iff]
  cases b <;> decide

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem gold_bounded_nonhalt (n : Nat) (hn : 4 ≤ n)
    (hb : n ≤ 102) (he : Even n) :
    ¬ ∃ t : Nat, (SeedBB1.run (goldMachine n) t).halted = true := by
  change ¬ Stops (!SeedGoldbachBB.pairExists n)
  exact (nonstops_iff _).mpr (SeedBB1Progress.goldbach_even_through_102 n hn hb he)

end SeedBB1Encoding

open SeedBB1Encoding

theorem solution (n : Nat) (hn : 4 ≤ n)
    (hb : n ≤ 102) (he : Even n) :
    ¬ ∃ t : Nat, (SeedBB1.run (goldMachine n) t).halted = true := by
  exact SeedBB1Encoding.gold_bounded_nonhalt n hn hb he
