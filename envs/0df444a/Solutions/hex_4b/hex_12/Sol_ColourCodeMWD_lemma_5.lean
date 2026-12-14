-- Prove2me | solution 1 for ColourCodeMWD.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:48.590679+00:00
-- url     : https://prove2.me/submissions/b52917e3-307c-4bf1-9c2f-808fdcdba814

import Mathlib
import Definitions.hex_76.hex_67.Def_ColourCodeMWD_ThreeSAT

set_option autoImplicit false

open ColourCodeMWD MIPRE.SAT

private def extendBits {n m : ℕ} (x : Fin n → Bool) (y : Bool) (z : Fin m → Bool) :
    PrimeVar n m → Bool
  | .Y => y
  | .X i => x i
  | .Z i => z i

private theorem holds_pairs {n : ℕ} (F : ThreeSAT (Fin n))
    (w : PrimeVar n F.length → Bool) :
    (lemma5Formula F).Holds w ↔
      ∀ i : Fin F.length,
        let x := fun j => w (PrimeVar.X j)
        ((F.get i).l₁.eval x || (F.get i).l₂.eval x || w (.Z i)) = true ∧
        ((F.get i).l₃.eval x || w .Y || !w (.Z i)) = true := by
  simp only [ThreeSAT.Holds, lemma5Formula, List.mem_flatMap, List.mem_finRange,
    true_and, forall_exists_index]
  rw [forall_comm]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  rfl

theorem solution {n : ℕ} (F : ThreeSAT (Fin n)) :
    (lemma5Formula F).length = 2 * F.length ∧
    (∀ x : Fin n → Bool, ∃ w : PrimeVar n F.length → Bool,
      w PrimeVar.Y = true ∧ (∀ i, w (PrimeVar.X i) = x i) ∧ (lemma5Formula F).Holds w) ∧
    ((∃ w : PrimeVar n F.length → Bool, w PrimeVar.Y = false ∧ (lemma5Formula F).Holds w) ↔
      F.Satisfiable) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [lemma5Formula, List.length_flatMap, List.map_const',
      List.sum_replicate, Nat.mul_comm]
  · intro x
    refine ⟨extendBits x true (fun _ => true), rfl, fun _ => rfl, ?_⟩
    rw [holds_pairs]
    simp [extendBits]
  · constructor
    · rintro ⟨w, hy, hw⟩
      refine ⟨fun j => w (.X j), ?_⟩
      rw [ThreeSAT.Holds, List.forall_mem_iff_get]
      intro i
      obtain ⟨h₁, h₂⟩ := (holds_pairs F w).mp hw i
      cases hz : w (.Z i) with
      | false =>
        simp only [hz, Bool.or_false] at h₁
        simp only [Clause3.eval, h₁, Bool.true_or]
      | true =>
        simp only [hy, hz, Bool.not_true, Bool.or_false] at h₂
        simp only [Clause3.eval, h₂, Bool.or_true]
    · rintro ⟨x, hx⟩
      refine ⟨extendBits x false (fun i => (F.get i).l₃.eval x), rfl, ?_⟩
      rw [holds_pairs]
      intro i
      refine ⟨hx _ (List.get_mem F i), ?_⟩
      simp [extendBits]
