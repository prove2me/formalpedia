-- Prove2me | solution 1 for RevisitXor.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:27:20.55822+00:00
-- url     : https://prove2.me/submissions/1e4d6a31-2258-453b-9b25-fa9bc90d4e60

import Mathlib
import Definitions.hex_72.hex_c6.Def_RevisitXor_corr
import Definitions.hex_fe.hex_e2.Def_RevisitXor_mm
import Definitions.hex_fb.hex_48.Def_RevisitXor_validSeqs

open RevisitXor OAI.MatchingSmoothing

lemma revisitXor_eq2_corr {m : ℕ} (h : Cube m × Cube m → ZMod 2) (π : Pairing (Cube m)) :
    (2 : ℝ) ^ m * corr h (mm π) = ∑ y : Cube m, wDir h y (π.1 y) := by
  have hc : (Fintype.card (Cube m) : ℝ) = 2 ^ m := by simp
  unfold corr wDir mm
  rw [Fintype.card_prod, Nat.cast_mul, hc, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.mul_sum]
  simp only [Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [add_comm (h (x, y))]
  congr 1
  have : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

lemma revisitXor_eq2_edge {m : ℕ} (h : Cube m × Cube m → ZMod 2) (π : Pairing (Cube m))
    (xs : Fin (2 ^ m / 2) → Sym2 (Cube m)) (hxs : xs ∈ validSeqs m)
    (hπ : ∀ y : Cube m, ∃ j, xs j = s(y, π.1 y)) (j : Fin (2 ^ m / 2)) :
    (∑ y : Cube m, if y ∈ xs j then wDir h y (π.1 y) else 0) = wEdge h (xs j) := by
  simp only [validSeqs, Finset.mem_filter, Finset.mem_univ, true_and, IsEdgeSeq] at hxs
  obtain ⟨hdiag, hdisj⟩ := hxs
  have key : ∀ y, y ∈ xs j → xs j = s(y, π.1 y) := by
    intro y hy
    obtain ⟨j', hj'⟩ := hπ y
    by_cases hjj : j' = j
    · subst hjj; exact hj'
    · exact absurd hy (hdisj j' j hjj y (by rw [hj']; exact Sym2.mem_mk_left _ _))
  have hd := hdiag j
  revert key hd
  induction xs j using Sym2.ind with
  | _ a b =>
  intro key hd
  have hab : a ≠ b := by simpa using hd
  have hb : b = π.1 a := Sym2.congr_right.mp (key a (Sym2.mem_mk_left _ _))
  have hpb : π.1 b = a := by rw [hb]; exact π.2.1 a
  simp only [Sym2.mem_iff]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hf : Finset.univ.filter (fun y => y = a ∨ y = b) = {a, b} := by
    ext y; simp
  rw [hf, Finset.sum_pair hab, hpb, ← hb]
  simp [wEdge, hab]

theorem solution {m : ℕ} (h : Cube m × Cube m → ZMod 2) (π : Pairing (Cube m))
    (xs : Fin (2 ^ m / 2) → Sym2 (Cube m)) (hxs : xs ∈ validSeqs m)
    (hπ : ∀ y : Cube m, ∃ j, xs j = s(y, π.1 y)) :
    (2 : ℝ) ^ m * corr h (mm π) = W h xs := by
  rw [revisitXor_eq2_corr, W]
  simp only [← revisitXor_eq2_edge h π xs hxs hπ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hxs' := hxs
  simp only [validSeqs, Finset.mem_filter, Finset.mem_univ, true_and, IsEdgeSeq] at hxs'
  obtain ⟨j, hj⟩ := hπ y
  rw [Finset.sum_eq_single j]
  · rw [if_pos (by rw [hj]; exact Sym2.mem_mk_left _ _)]
  · intro j' _ hne
    rw [if_neg (hxs'.2 j j' (Ne.symm hne) y (by rw [hj]; exact Sym2.mem_mk_left _ _))]
  · simp
