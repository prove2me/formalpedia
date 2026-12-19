-- Prove2me | solution 1 for RobustTrust.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:42:53.577953+00:00
-- url     : https://prove2.me/submissions/5a7185d1-a980-4678-ba0a-6d19f1e7b1e1

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

open RobustTrust

private def Good {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (a : ℝ) : Prop :=
  a ∈ Icc (0 : ℝ) 1 ∧ ∃ B, IsRowStochastic B ∧ RowsEqual (P * garbling a B)

private theorem fromMatrix {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ} {a : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (G : Matrix (Fin k) (Fin k) ℝ)
    (hg : IsRowStochastic G) (hd : ∀ i, a ≤ G i i) (he : RowsEqual (P * G)) : Good P a := by
  let B := Matrix.of fun i j => (G i j - a * (1 : Matrix (Fin k) (Fin k) ℝ) i j) / (1 - a)
  have hp : 0 < 1 - a := by linarith
  refine ⟨⟨ha, ha'.le⟩, B, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    apply div_nonneg _ hp.le
    by_cases h : i = j
    · subst j; simpa using sub_nonneg.mpr (hd i)
    · simpa [Matrix.one_apply, h] using hg.1 i j
  · intro i
    simp only [B, Matrix.of_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hg.2]
    simp [Matrix.one_apply, div_self hp.ne']
  · have e : garbling a B = G := by
      ext i j
      simp only [garbling, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B, Matrix.of_apply]
      rw [mul_div_cancel₀ _ hp.ne']
      ring
    rwa [e]

private theorem garbProps {k : ℕ} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {B : Matrix (Fin k) (Fin k) ℝ} (hb : IsRowStochastic B) :
    IsRowStochastic (garbling a B) ∧ ∀ i, a ≤ garbling a B i i := by
  have h := sub_nonneg.mpr ha.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    simp only [garbling, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    exact add_nonneg (mul_nonneg ha.1 (by split <;> norm_num)) (mul_nonneg h (hb.1 i j))
  · intro i
    simp [garbling, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.one_apply, hb.2]
  · intro i
    simpa [garbling] using mul_nonneg h (hb.1 i i)

private theorem realize {m : ℕ} (hm : 0 < m) (a t : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (ht : 0 < t) (ht' : t ≤ 1) (hsmall : m * a ≤ 1)
    (he : a = t * (1 - m * a) + (1 - t) * (1 - a)) :
    ∃ (k : ℕ) (P : Matrix (Fin (m+1)) (Fin k) ℝ), IsRowStochastic P ∧ mvaMat P = a := by
  let d (i j : Fin (m+2)) : ℝ := if i = j then 1 else 0
  let P : Matrix (Fin (m+1)) (Fin (m+2)) ℝ := Matrix.of fun i j =>
    Fin.cases (d 1 j) (fun l => t * d l.succ.succ j + (1 - t) * d 0 j) i
  have row0 (G : Matrix (Fin (m+2)) (Fin (m+2)) ℝ) (j : Fin (m+2)) :
      (P * G) 0 j = G 1 j := by simp [Matrix.mul_apply, P, d]
  have rowi (G : Matrix (Fin (m+2)) (Fin (m+2)) ℝ) (i : Fin m) (j : Fin (m+2)) :
      (P * G) i.succ j = t * G i.succ.succ j + (1-t) * G 0 j := by
    simp [Matrix.mul_apply, P, d, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨m + 2, P, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    have hd (l : Fin (m+2)) : 0 ≤ d l j := by unfold d; split <;> norm_num
    cases i using Fin.cases with
    | zero => exact hd 1
    | succ i =>
      exact add_nonneg (mul_nonneg ht.le (hd i.succ.succ)) (mul_nonneg (sub_nonneg.mpr ht') (hd 0))
  · intro i
    cases i using Fin.cases <;> simp [P, d, Finset.sum_add_distrib, ← Finset.mul_sum]
  let q : Fin (m+2) → ℝ := Fin.cases 0 (Fin.cases (1 - m * a) (fun _ => a))
  let u : Fin (m+2) → ℝ := Fin.cases a (Fin.cases (1 - a) (fun _ => 0))
  let G : Matrix (Fin (m+2)) (Fin (m+2)) ℝ := Matrix.of fun i j =>
    Fin.cases (u j) (Fin.cases (t * q j + (1-t) * u j) (fun _ => q j)) i
  have hq : ∀ j, 0 ≤ q j := by
    intro j
    cases j using Fin.cases with
    | zero => simp [q]
    | succ j =>
      cases j using Fin.cases with
      | zero => exact sub_nonneg.mpr hsmall
      | succ _ => exact ha
  have hu : ∀ j, 0 ≤ u j := by
    intro j
    cases j using Fin.cases with
    | zero => simpa [u] using ha
    | succ j =>
      cases j using Fin.cases with
      | zero => exact sub_nonneg.mpr ha'.le
      | succ _ => exact le_rfl
  have sq : ∑ j, q j = 1 := by simp [q, Fin.sum_univ_succ]
  have su : ∑ j, u j = 1 := by simp [u, Fin.sum_univ_succ]
  have good : Good P a := by
    apply fromMatrix ha ha' G
    · constructor
      · intro i j
        cases i using Fin.cases with
        | zero => exact hu j
        | succ i =>
          cases i using Fin.cases with
          | zero =>
            exact add_nonneg (mul_nonneg ht.le (hq j)) (mul_nonneg (sub_nonneg.mpr ht') (hu j))
          | succ i => exact hq j
      · intro i
        cases i using Fin.cases with
        | zero => exact su
        | succ i =>
          cases i using Fin.cases with
          | zero =>
            change ∑ j, (t * q j + (1-t) * u j) = 1
            simp [Finset.sum_add_distrib, ← Finset.mul_sum, sq, su]
          | succ i => exact sq
    · intro i
      cases i using Fin.cases with
      | zero => exact le_rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => exact he.le
        | succ i => exact le_rfl
    · have hr (i : Fin (m+1)) (j : Fin (m+2)) : (P * G) i j = G 1 j := by
        cases i using Fin.cases with
        | zero => exact row0 G j
        | succ i => rw [rowi]; rfl
      exact fun i i' => funext fun j => (hr i j).trans (hr i' j).symm
  change sSup {x | Good P x} = a
  refine le_antisymm ?_ (le_csSup (s := {x | Good P x}) ⟨1, fun _ h => h.1.2⟩ good)
  refine csSup_le ⟨a, good⟩ ?_
  rintro x ⟨hx, B, hb, rows⟩
  let H := garbling x B
  obtain ⟨hs, hd⟩ := garbProps hx hb
  let z : Fin m := ⟨0, hm⟩
  have rel (i : Fin m) (j : Fin (m+2)) : H 1 j = t * H i.succ.succ j + (1-t) * H 0 j :=
    (row0 H j).symm.trans ((congrFun (rows 0 i.succ) j).trans (rowi H i j))
  have bound (i : Fin m) : x ≤ H z.succ.succ i.succ.succ := by
    have e := (rel i i.succ.succ).symm.trans (rel z i.succ.succ)
    rw [← mul_left_cancel₀ ht.ne' (add_right_cancel e)]
    exact hd _
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have ub (i : Fin (m+2)) : H i 0 + H i 1 + (∑ j : Fin m, H i j.succ.succ) = 1 := by
    have h : ∑ j, H i j = 1 := hs.2 i
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    rw [add_assoc]; exact h
  have b0 : H 0 1 ≤ 1 - x := by
    have hs0 : 0 ≤ ∑ j : Fin m, H 0 j.succ.succ := Finset.sum_nonneg (fun j _ => hs.1 _ _)
    have h00 : x ≤ H 0 0 := hd _
    linarith [ub 0]
  have bz : H z.succ.succ 1 ≤ 1 - m * x := by
    have hn : 0 ≤ H z.succ.succ 0 := hs.1 _ _
    linarith [ub z.succ.succ]
  have hxx : x ≤ H 1 1 := hd _
  by_contra! h
  have hmx := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) m)
  linarith only [h, he, hxx, rel z 1, mul_le_mul_of_nonneg_left
    (bz.trans (sub_le_sub_left hmx 1)) ht.le,
    mul_le_mul_of_nonneg_left (b0.trans (sub_le_sub_left h.le 1)) (sub_nonneg.mpr ht')]

theorem solution (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Icc (1 / (n : ℝ)) (1 / 2)) :
    ∃ (k : ℕ) (Pm : Matrix (Fin n) (Fin k) ℝ), IsRowStochastic Pm ∧ mvaMat Pm = α := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hm : 0 < m := by omega
    have hp : 0 < (m : ℝ) := by exact_mod_cast hm
    have ha : 0 < α := lt_of_lt_of_le (by positivity) hα.1
    have ha' : α < 1 := by linarith [hα.2]
    by_cases h : m = 1
    · subst m
      apply realize (m := 1) (by decide) α 1 ha.le ha' (by norm_num) (by norm_num)
      · norm_num; exact ha'.le
      · norm_num at hα ⊢; linarith
    have hm' : 2 ≤ m := by omega
    by_cases hma : 1 / (m : ℝ) ≤ α
    · obtain ⟨k, P, hP, e⟩ := ih hm' ⟨hma, hα.2⟩
      let Q : Matrix (Fin (m+1)) (Fin k) ℝ := Matrix.of (Fin.cases (P ⟨0, hm⟩) P)
      have eq (G : Matrix (Fin k) (Fin k) ℝ) : RowsEqual (Q * G) ↔ RowsEqual (P * G) := by
        constructor
        · intro he i j
          exact he i.succ j.succ
        · intro he i j
          have hq (l : Fin (m+1)) : (Q * G) l = (P * G) ⟨0, hm⟩ := by
            cases l using Fin.cases with
            | zero => rfl
            | succ l => exact he l _
          exact (hq i).trans (hq j).symm
      refine ⟨k, Q, ⟨?_, ?_⟩, ?_⟩
      · intro i j
        cases i using Fin.cases with
        | zero => exact hP.1 ⟨0, hm⟩ j
        | succ l => exact hP.1 l j
      · intro i
        cases i using Fin.cases with
        | zero => exact hP.2 ⟨0, hm⟩
        | succ l => exact hP.2 l
      · unfold mvaMat; simp_rw [eq]; exact e
    have hsm : (m : ℝ) * α < 1 := by
      rw [mul_comm]; exact (lt_div_iff₀ hp).mp (lt_of_not_ge hma)
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm'
    have ht : 0 < ((m : ℝ) - 1) * α := mul_pos (by linarith) ha
    let t := (1 - 2 * α) / (((m : ℝ) - 1) * α)
    apply realize hm α t ha.le ha'
    · exact div_pos (by nlinarith) ht
    · apply (div_le_iff₀ ht).mpr
      have hl := (div_le_iff₀ (by positivity : (0 : ℝ) < ↑(m+1))).mp hα.1
      push_cast at hl; nlinarith
    · exact hsm.le
    · have ee : t * (((m : ℝ) - 1) * α) = 1 - 2 * α := div_mul_cancel₀ _ ht.ne'
      linarith only [ee]
