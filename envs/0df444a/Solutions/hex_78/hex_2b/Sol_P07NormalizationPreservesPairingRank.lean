-- Prove2me | solution 1 for P07NormalizationPreservesPairingRank
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T17:10:39.491278+00:00
-- url     : https://prove2.me/submissions/a511804a-ddbd-448b-acc6-7427b9b16e29

import Definitions.hex_15.hex_9a.Def_P07NormalizationShears
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace P07FourForm.Normalize

def pairingAt (g : Support → Field) (s t : Support) : Field :=
  if Disjoint s t then g (s ∪ t) else 0

theorem pairing_shear (g : Support → Field) (s t : Support)
    (a b : Fin 8) (hab : a ≠ b) :
    pairingAt (shear g a b 1) s t = pairingAt g s t +
      (if b ∈ s ∧ a ∉ s then pairingAt g (insert a (s.erase b)) t else 0) +
      (if b ∈ t ∧ a ∉ t then pairingAt g s (insert a (t.erase b)) else 0) := by
  have htwo : (2 : Field) = 0 := by decide
  have hboth (hs : b ∈ s) (ht : b ∈ t) : ¬Disjoint s t := by
    intro hd
    exact Finset.disjoint_left.mp hd hs ht
  have hleft (ht : b ∉ t) : Disjoint (s.erase b) t ↔ Disjoint s t := by
    simpa [Finset.erase_eq_of_notMem ht] using
      (Finset.disjoint_erase_comm (s := s) (t := t) (a := b))
  have hright (hs : b ∉ s) : Disjoint s (t.erase b) ↔ Disjoint s t := by
    simpa [Finset.erase_eq_of_notMem hs] using
      (Finset.disjoint_erase_comm (s := s) (t := t) (a := b)).symm
  have hunion (hs : b ∈ s) (ht : b ∈ t) :
      s.erase b ∪ t = s ∪ t.erase b := by
    ext x
    by_cases hx : x = b <;> simp [hx, hs, ht]
  by_cases hbs : b ∈ s <;> by_cases hbt : b ∈ t <;>
    by_cases has : a ∈ s <;> by_cases hat : a ∈ t <;>
    simp [pairingAt, shear, Finset.disjoint_insert_left, Finset.disjoint_insert_right,
      Finset.mem_union, Finset.erase_union_distrib, Finset.erase_eq_of_notMem,
      hboth, hleft, hright, hunion, Finset.disjoint_erase_comm,
      hbs, hbt, has, hat, hab, htwo] <;>
    (try split_ifs) <;> (try simp_all) <;> (try ring_nf) <;> (try simp [htwo])

abbrev eligible (a b : Fin 8) (p : Pair) : Prop := b ∈ p.1 ∧ a ∉ p.1

noncomputable def replacement (a b : Fin 8) (p : Pair) : Pair :=
  if h : eligible a b p then
    ⟨insert a (p.1.erase b), by
      have hn : a ∉ p.1.erase b := by simp [h.2]
      rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem h.1, p.2]
    ⟩
  else p

noncomputable def N (a b : Fin 8) : Matrix Pair Pair Field :=
  fun p q => if eligible a b q then if p = replacement a b q then 1 else 0 else 0

theorem right_mul_N (M : Matrix Pair Pair Field) (a b : Fin 8) (p q : Pair) :
    (M * N a b) p q = if eligible a b q then M p (replacement a b q) else 0 := by
  classical
  simp [Matrix.mul_apply, N]

theorem left_mul_N (M : Matrix Pair Pair Field) (a b : Fin 8) (p q : Pair) :
    (Matrix.transpose (N a b) * M) p q =
      if eligible a b p then M (replacement a b p) q else 0 := by
  classical
  simp [Matrix.mul_apply, N]

theorem cross_zero (g : Support → Field) (a b : Fin 8) :
    (Matrix.transpose (N a b) * pairing g) * N a b = 0 := by
  classical
  ext p q
  rw [right_mul_N, left_mul_N]
  by_cases hp : eligible a b p <;> by_cases hq : eligible a b q
  · have hpa : a ∈ (replacement a b p).1 := by
      simp only [replacement, dif_pos hp, Finset.mem_insert, true_or]
    have hqa : a ∈ (replacement a b q).1 := by
      simp only [replacement, dif_pos hq, Finset.mem_insert, true_or]
    have hd : ¬Disjoint (replacement a b p).1 (replacement a b q).1 := by
      intro h
      exact Finset.disjoint_left.mp h hpa hqa
    simp [hp, hq, pairing, hd]
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]

theorem shear_pairing_expansion (g : Support → Field) (a b : Fin 8) (hab : a ≠ b) :
    pairing (shear g a b 1) =
      pairing g + Matrix.transpose (N a b) * pairing g + pairing g * N a b := by
  classical
  ext p q
  simp only [Matrix.add_apply, left_mul_N, right_mul_N]
  have h := pairing_shear g p.1 q.1 a b hab
  by_cases hp : eligible a b p <;> by_cases hq : eligible a b q <;>
    simp only [hp, hq, if_true, if_false, replacement, dif_pos, dif_neg] <;>
    simpa [pairing, pairingAt, eligible, hp, hq] using h

theorem pairing_congruence (g : Support → Field) (a b : Fin 8) (hab : a ≠ b) :
    pairing (shear g a b 1) =
      (1 + Matrix.transpose (N a b)) * pairing g * (1 + N a b) := by
  classical
  rw [shear_pairing_expansion g a b hab]
  have hz := cross_zero g a b
  simp [add_mul, mul_add, hz, add_assoc]

private theorem shear_twice (g : Support → Field) (a b : Fin 8) :
    shear (shear g a b 1) a b 1 = g := by
  have htwo (x : Field) : x + x = 0 := by
    rw [← two_mul]
    have h : (2 : Field) = 0 := by decide
    rw [h, zero_mul]
  funext s
  by_cases h : b ∈ s ∧ a ∉ s
  · simp [shear, h, add_assoc, htwo]
  · simp [shear, h]

private theorem pairing_shear_rank_le (g : Support → Field)
    (a b : Fin 8) (hab : a ≠ b) :
    (pairing (shear g a b 1)).rank ≤ (pairing g).rank := by
  rw [pairing_congruence g a b hab]
  calc
    _ ≤ ((1 + Matrix.transpose (N a b)) * pairing g).rank :=
      Matrix.rank_mul_le_left _ _
    _ ≤ (pairing g).rank := Matrix.rank_mul_le_right _ _

theorem pairing_shear_rank (g : Support → Field)
    (a b : Fin 8) (hab : a ≠ b) (c : Field) :
    (pairing (shear g a b c)).rank = (pairing g).rank := by
  have hc : c = 0 ∨ c = 1 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with rfl | rfl
  · have hz : shear g a b 0 = g := by
      funext s
      simp [shear]
    rw [hz]
  · apply le_antisymm (pairing_shear_rank_le g a b hab)
    have h := pairing_shear_rank_le (shear g a b 1) a b hab
    rwa [shear_twice] at h

private theorem pairing_rank_fold (coeff : Fin 8 → Fin 8 → Field)
    (ps : List (Fin 8 × Fin 8)) (g : Support → Field)
    (hvalid : ∀ p ∈ ps, p.1 ≠ p.2) :
    (pairing (ps.foldl (fun h p => shear h p.1 p.2 (coeff p.1 p.2)) g)).rank =
      (pairing g).rank := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have ht : ∀ q ∈ ps, q.1 ≠ q.2 := by
      intro q hq
      exact hvalid q (by simp [hq])
    rw [ih _ ht, pairing_shear_rank g p.1 p.2 (hvalid p (by simp))]

private theorem steps_distinct : ∀ p ∈ steps, p.1 ≠ p.2 := by decide

theorem normalization_preserves_pairing_rank (g : Support → Field) :
    (pairing (normalize g)).rank = (pairing g).rank := by
  exact pairing_rank_fold (fun a b => g (insert b (A.erase a))) steps g steps_distinct

end P07FourForm.Normalize

theorem solution : ∀ g : P07FourForm.Normalize.Support → ZMod 2,
    (P07FourForm.pairing (P07FourForm.Normalize.normalize g)).rank =
      (P07FourForm.pairing g).rank := by
  exact P07FourForm.Normalize.normalization_preserves_pairing_rank

#print axioms solution
