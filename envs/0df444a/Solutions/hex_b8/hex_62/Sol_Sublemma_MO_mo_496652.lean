-- Prove2me | solution 1 for Sublemma.MO.mo_496652
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:13.646485+00:00
-- url     : https://prove2.me/submissions/37c578a3-31bb-46ab-827b-3b94b34112fa

import Mathlib
import Definitions.hex_bb.hex_0e.Def_Sublemma_Rem_mo_496652

set_option autoImplicit false

open Problem

open Problem

-- Same argument as the merged proof: `scan` returns the largest feasible product `x*y ≤ t` (two-pointer
-- invariant), and the largest divisor `≤ √N` pairs with the smallest divisor `≥ √N`.
private def feasible (t : ℕ) (L R : List ℕ) (z : ℕ) : Prop :=
  z = 0 ∨ ∃ x ∈ L, ∃ y ∈ R, z = x*y ∧ z ≤ t

private theorem scan_spec (t : ℕ) (L R : List ℕ)
    (hL : L.Pairwise (· ≤ ·)) (hR : R.Pairwise (· ≥ ·)) :
    IsGreatest {z | feasible t L R z} (scan t L R).1 ∧
      (scan t L R).2 ≤ L.length + R.length := by
  induction L generalizing R with
  | nil => simp [scan, feasible, IsGreatest, upperBounds]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hL
    induction R with
    | nil => simp [scan, feasible, IsGreatest, upperBounds]
    | cons y ys ih' =>
      obtain ⟨hy,ht⟩ := List.pairwise_cons.mp hR
      rw [scan]
      split
      next fit =>
        obtain ⟨⟨mem,bound⟩,count⟩ := ih (y::ys) hs hR
        refine ⟨⟨?_, fun q hq => ?_⟩, by simp only [List.length_cons] at count ⊢; omega⟩
        · change feasible _ _ _ (max (x*y) (scan t xs (y::ys)).1)
          rcases max_choice (x*y) (scan t xs (y::ys)).1 with h|h <;> rw [h]
          · exact .inr ⟨x,by simp,y,by simp,rfl,fit⟩
          · exact mem.imp_right fun ⟨a,ha,h⟩ => ⟨a,.tail _ ha,h⟩
        change q ≤ max (x*y) (scan t xs (y::ys)).1
        rcases hq with rfl|⟨a,ha,b,hb,rfl,le⟩
        · exact Nat.zero_le _
        rcases List.mem_cons.mp ha with rfl|ha
        · exact (Nat.mul_le_mul_left _ ((List.mem_cons.mp hb).elim (·.le) (hy b))).trans (le_max_left ..)
        · exact (bound (.inr ⟨a,ha,b,hb,rfl,le⟩)).trans (le_max_right ..)
      next fail =>
        obtain ⟨⟨mem,bound⟩,count⟩ := ih' ht
        refine ⟨⟨mem.imp_right fun ⟨a,ha,b,hb,h⟩ => ⟨a,ha,b,.tail _ hb,h⟩, fun q hq => bound ?_⟩,
          by simp only [List.length_cons] at count ⊢; omega⟩
        rcases hq with h|⟨a,ha,b,hb,rfl,le⟩
        · exact .inl h
        rcases List.mem_cons.mp hb with rfl|hb
        · exact (fail ((Nat.mul_le_mul_right _ ((List.mem_cons.mp ha).elim (·.ge) (hx a))).trans le)).elim
        · exact .inr ⟨a,ha,b,hb,rfl,le⟩

theorem solution : ∀ (A B : ℕ) (L R : List ℕ), 0 < A → 0 < B →
    L.Pairwise (· ≤ ·) → R.Pairwise (· ≥ ·) →
    (∀ u, u ∈ L ↔ u ∣ A) → (∀ v, v ∈ R ↔ v ∣ B) →
    let N := A*B
    let result := scan N.sqrt L R
    let lo := result.1
    let hi := N/lo
    lo ∣ N ∧ hi ∣ N ∧ lo*hi = N ∧ lo^2 ≤ N ∧ N ≤ hi^2 ∧
      (∀ d, d ∣ N → d ≤ lo ∨ hi ≤ d) ∧ result.2 ≤ L.length + R.length := by
  intro A B L R hA hB hL hR dL dR
  dsimp only
  obtain ⟨⟨mem,bound⟩,count⟩ := scan_spec (A*B).sqrt L R hL hR
  set N := A*B
  set lo := (scan N.sqrt L R).1
  have lower (d : ℕ) (hd : d ∣ N) (hs : d^2 ≤ N) : d ≤ lo := by
    obtain ⟨a,b,ha,hb,eq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    exact bound (Or.inr ⟨a,(dL a).2 ha,b,(dR b).2 hb,eq,Nat.le_sqrt'.2 hs⟩)
  have hp : 0 < lo := lower 1 (one_dvd _) (by rw [one_pow]; exact Nat.mul_pos hA hB)
  rcases mem with h|⟨a,ha,b,hb,he,hs⟩
  · omega
  have hd : lo ∣ N := he ▸ Nat.mul_dvd_mul ((dL _).1 ha) ((dR _).1 hb)
  have eq : lo * (N / lo) = N := Nat.mul_div_cancel' hd
  have loSq := Nat.le_sqrt'.mp hs
  refine ⟨hd, Nat.div_dvd_of_dvd hd, eq, loSq,
    by nlinarith [Nat.mul_le_mul_right (N / lo) (show lo ≤ N / lo by nlinarith)], fun d dd => ?_, count⟩
  by_cases h : d^2 ≤ N
  · exact .inl (lower d dd h)
  have e : N / d ≤ d := Nat.div_le_of_le_mul (by nlinarith)
  have de := Nat.mul_div_cancel' dd
  exact .inr (Nat.div_le_of_le_mul (by nlinarith [Nat.mul_le_mul_left d (lower _ (Nat.div_dvd_of_dvd dd)
    (by nlinarith [Nat.mul_le_mul_right (N / d) e]))]))
