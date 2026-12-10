-- Prove2me | solution 1 for seed_bb1_unified_cnf_iff
-- status  : ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T03:07:46.60256+00:00
-- url     : https://prove2.me/submissions/b36ceef5-d70a-4a5d-978a-d69af20f5f39

import Mathlib
import Definitions.hex_1d.hex_d0.Def_seed_bb1_unified_core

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

namespace SeedBB1Encoding

theorem legendre_point (n : Nat) :
    (¬ ∃ t : Nat, (SeedBB1.run (legendreMachine n) t).halted = true) ↔
      ∃ p ∈ Set.Ioo (n^2) ((n+1)^2), Nat.Prime p := by
  change (¬ Stops (!SeedBB1Progress.legendreBit n)) ↔ _
  rw [nonstops_iff, SeedBB1Progress.legendreBit, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, hprime⟩
    exact ⟨p.val, ⟨hp, p.isLt⟩, hprime⟩
  · rintro ⟨p, hp, hprime⟩
    exact ⟨⟨p, hp.2⟩, hp.1, hprime⟩

end SeedBB1Encoding

namespace SeedBB1SAT

theorem key_correct (n : Nat) (F : (Fin n → Bool) → Bool) :
    Key n F = true ↔ ∃ a : Fin n → Bool, F a = true := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨Fin.elim0, h⟩
    · rintro ⟨a, ha⟩
      have e : a = (Fin.elim0 : Fin 0 → Bool) := by
        funext i
        exact Fin.elim0 i
      simpa only [Key, ← e] using ha
  | succ n ih =>
    simp only [Key, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact ⟨Fin.cases false a, ha⟩
      · exact ⟨Fin.cases true a, ha⟩
    · rintro ⟨a, ha⟩
      have e : Fin.cases (a 0) (fun i : Fin n => a i.succ) = a := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      cases h : a 0 with
      | false =>
        left
        refine ⟨fun i => a i.succ, ?_⟩
        have ef : Fin.cases false (fun i : Fin n => a i.succ) = a := by
          simpa only [h] using e
        rw [ef]
        exact ha
      | true =>
        right
        refine ⟨fun i => a i.succ, ?_⟩
        have ef : Fin.cases true (fun i : Fin n => a i.succ) = a := by
          simpa only [h] using e
        rw [ef]
        exact ha

end SeedBB1SAT

namespace SeedBB1Unified

theorem key_correct (q : Query) : Key q = true ↔ Meaning q := by
  cases q with
  | sat n F => exact SeedBB1SAT.key_correct n F
  | goldbach n => exact SeedGoldbachBB.pair_correct n
  | legendre n =>
    change SeedBB1Progress.legendreBit n = true ↔ _
    exact (SeedBB1Encoding.nonstops_iff _).symm.trans
      (SeedBB1Encoding.legendre_point n)
  | twin p => simp [Key, Meaning, SeedBB1Encoding.twinBit]
  | sieve p => simp [Key, Meaning, SeedBB1Encoding.candidateBit]
  | collatz n t => simp [Key, Meaning, SeedBB1Encoding.collatzBit]

end SeedBB1Unified

namespace SeedBB1Unified

theorem machine_correct (q : Query) : Halts q ↔ Meaning q := by
  change SeedBB1Encoding.Stops (Key q) ↔ _
  rw [SeedBB1Encoding.stops_iff, key_correct]

end SeedBB1Unified

namespace SeedBB1Unified

theorem sat_iff (n : Nat) (F : (Fin n → Bool) → Bool) :
    Halts (.sat n F) ↔ ∃ a : Fin n → Bool, F a = true :=
  machine_correct _

end SeedBB1Unified

namespace SeedBB1Unified

theorem cnf_iff {n : Nat} (F : CNF n) :
    Halts (.sat n (evalCNF F)) ↔
      ∃ a : Fin n → Bool, evalCNF F a = true :=
  sat_iff _ _

end SeedBB1Unified

open SeedBB1Unified

theorem solution {n : Nat} (F : CNF n) :
    Halts (.sat n (evalCNF F)) ↔
      ∃ a : Fin n → Bool, evalCNF F a = true := by
  exact SeedBB1Unified.cnf_iff F
