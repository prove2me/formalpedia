-- Prove2me | solution 1 for ProperEqExtensive.PartRed.partInst_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:36:19.134316+00:00
-- url     : https://prove2.me/submissions/b3b8110a-44c6-4df4-91b4-a2a63390468a

import Mathlib
import Definitions.hex_2d.hex_b2.Def_ProperEqExtensive_PartRed
import Theorems.hex_0f.hex_6f.Thm_ProperEqExtensive_lemma_3_5
import Theorems.hex_87.hex_54.Thm_ProperEqExtensive_lemma_3_6
namespace ProperEqExtensive.PartRed
open ProperEqExtensive
theorem pr1e_foldl_len {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α) :
    (l.foldl (fun vals g => vals ++ [f vals g]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons g l ih => simp [List.foldl_cons, ih]; omega
theorem pr1e_foldl_prefix {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α) :
    ∃ r, l.foldl (fun vals g => vals ++ [f vals g]) acc = acc ++ r := by
  induction l generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons g l ih =>
    obtain ⟨r, hr⟩ := ih (acc ++ [f acc g])
    exact ⟨[f acc g] ++ r, by simp [List.foldl_cons, hr]⟩
theorem pr1e_foldl_get {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α)
    (j : ℕ) (hj : j < l.length) :
    (l.foldl (fun vals g => vals ++ [f vals g]) acc)[acc.length + j]? =
      some (f ((l.foldl (fun vals g => vals ++ [f vals g]) acc).take (acc.length + j)) l[j]) := by
  induction l generalizing acc j with
  | nil => simp at hj
  | cons g l ih =>
    cases j with
    | zero =>
      obtain ⟨r, hr⟩ := pr1e_foldl_prefix f l (acc ++ [f acc g])
      rw [List.foldl_cons, hr]
      simp
    | succ j =>
      have := ih (acc ++ [f acc g]) j (by simpa using hj)
      simp only [List.length_append, List.length_singleton] at this
      have e : acc.length + (j + 1) = acc.length + 1 + j := by omega
      rw [List.foldl_cons, e, this]
      simp
theorem pr1e_values_get (C : Circuit) (inp : ℕ → ℝ) (j : ℕ) (hj : j < C.gates.length) :
    (C.values inp)[j]? = some (C.gates[j].eval inp ((C.values inp).take j)) := by
  have := pr1e_foldl_get (fun vals g => Gate.eval inp vals g) C.gates [] j hj
  simpa [Circuit.values] using this
theorem pr1e_supports_get (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    C.supports[j]? = some (C.gates[j].supp (C.supports.take j)) := by
  have := pr1e_foldl_get (fun acc g => Gate.supp acc g) C.gates [] j hj
  simpa [Circuit.supports] using this
theorem pr1e_vstep (C : Circuit) (inp : ℕ → ℝ) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    (C.values inp).getD j 0 = g.eval inp (C.values inp) := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, pr1e_values_get C inp j hj, hgj]
  cases g <;> simp_all [Gate.eval, Gate.args, List.getD_eq_getElem?_getD]
theorem pr1e_sstep (C : Circuit) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    C.supports.getD j ∅ = g.supp C.supports := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, pr1e_supports_get C j hj, hgj]
  cases g <;> simp_all [Gate.supp, Gate.args, List.getD_eq_getElem?_getD, List.getElem?_take]
theorem pr1e_flat {α : Type} (B : ℕ → List α) (hB : ∀ q, (B q).length = 4) (k : ℕ) :
    (List.ofFn fun i : Fin k => B i.val).flatten.length = 4 * k ∧
    ∀ q r, q < k → r < 4 →
      (List.ofFn fun i : Fin k => B i.val).flatten[4 * q + r]? = (B q)[r]? := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.flatten_singleton]
    refine ⟨by simp [ih.1, hB]; ring, ?_⟩
    intro q r hq hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · rw [List.getElem?_append_left (by rw [ih.1]; omega)]; exact ih.2 q r hq hr
    · rw [List.getElem?_append_right (by rw [ih.1]; omega), ih.1]; congr 1; omega
theorem pr1e_gates_eq {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) :
    partGates w a b c =
      [Gate.input (d + 1), Gate.const b, Gate.mul 1 0, Gate.const a, Gate.add 3 2, Gate.input 0,
        Gate.const 0] ++
      (List.ofFn fun i : Fin d => (fun q : ℕ =>
        [Gate.input (q + 1), Gate.const (if h : q < d then ((w ⟨q, h⟩ : ℤ) : ℚ) else 0),
          Gate.mul (7 + 4 * q + 1) (7 + 4 * q), Gate.add (6 + 4 * q) (7 + 4 * q + 2)]) i.val).flatten ++
      [Gate.const (-1 / 2), Gate.mul (4 * d + 7) 5, Gate.const (-1), Gate.mul (4 * d + 9) (4 * d + 6),
        Gate.const (-2), Gate.mul (4 * d + 11) 5, Gate.const 1, Gate.add (4 * d + 13) (4 * d + 10),
        Gate.add (4 * d + 14) (4 * d + 12), Gate.const c, Gate.mul (4 * d + 16) 4,
        Gate.mul (4 * d + 17) (4 * d + 15), Gate.add (4 * d + 8) (4 * d + 6),
        Gate.add (4 * d + 19) (4 * d + 18)] := by
  have h : (List.ofFn fun i : Fin d =>
      [Gate.input (i.val + 1), Gate.const ((w i : ℤ) : ℚ), Gate.mul (7 + 4 * i.val + 1) (7 + 4 * i.val),
        Gate.add (6 + 4 * i.val) (7 + 4 * i.val + 2)]) = (List.ofFn fun i : Fin d => (fun q : ℕ =>
        [Gate.input (q + 1), Gate.const (if h : q < d then ((w ⟨q, h⟩ : ℤ) : ℚ) else 0),
          Gate.mul (7 + 4 * q + 1) (7 + 4 * q), Gate.add (6 + 4 * q) (7 + 4 * q + 2)]) i.val) :=
    congrArg List.ofFn (funext fun i => by simp [i.isLt])
  unfold partGates
  rw [h]
theorem pr1e_blocks {d : ℕ} (w : Fin d → ℤ) :
    (List.ofFn fun i : Fin d => (fun q : ℕ =>
        [Gate.input (q + 1), Gate.const (if h : q < d then ((w ⟨q, h⟩ : ℤ) : ℚ) else 0),
          Gate.mul (7 + 4 * q + 1) (7 + 4 * q), Gate.add (6 + 4 * q) (7 + 4 * q + 2)]) i.val).flatten.length
        = 4 * d ∧
    ∀ q r, q < d → r < 4 →
      (List.ofFn fun i : Fin d => (fun q : ℕ =>
        [Gate.input (q + 1), Gate.const (if h : q < d then ((w ⟨q, h⟩ : ℤ) : ℚ) else 0),
          Gate.mul (7 + 4 * q + 1) (7 + 4 * q), Gate.add (6 + 4 * q) (7 + 4 * q + 2)]) i.val).flatten[4 * q + r]?
        = [Gate.input (q + 1), Gate.const (if h : q < d then ((w ⟨q, h⟩ : ℤ) : ℚ) else 0),
          Gate.mul (7 + 4 * q + 1) (7 + 4 * q), Gate.add (6 + 4 * q) (7 + 4 * q + 2)][r]? :=
  pr1e_flat (fun q : ℕ =>
        [Gate.input (q + 1), Gate.const (if h : q < d then ((w ⟨q, h⟩ : ℤ) : ℚ) else 0),
          Gate.mul (7 + 4 * q + 1) (7 + 4 * q), Gate.add (6 + 4 * q) (7 + 4 * q + 2)]) (fun _ => rfl) d
theorem pr1e_len {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) :
    (partGates w a b c).length = 4 * d + 21 := by
  rw [pr1e_gates_eq, List.length_append, List.length_append, (pr1e_blocks w).1]
  simp; ring
theorem pr1e_get_pre {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) (i : ℕ) (hi : i < 7) :
    (partGates w a b c)[i]? =
      [Gate.input (d + 1), Gate.const b, Gate.mul 1 0, Gate.const a, Gate.add 3 2, Gate.input 0,
        Gate.const 0][i]? := by
  rw [pr1e_gates_eq, List.append_assoc, List.getElem?_append_left (by simpa using hi)]
theorem pr1e_get_blk {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) (q r : ℕ) (hq : q < d) (hr : r < 4)
    (j : ℕ) (hj : j = 7 + 4 * q + r) :
    (partGates w a b c)[j]? =
      [Gate.input (q + 1), Gate.const (if h : q < d then ((w ⟨q, h⟩ : ℤ) : ℚ) else 0),
          Gate.mul (7 + 4 * q + 1) (7 + 4 * q), Gate.add (6 + 4 * q) (7 + 4 * q + 2)][r]? := by
  rw [pr1e_gates_eq, List.getElem?_append_left (by
      rw [List.length_append, (pr1e_blocks w).1]; simp; omega),
    List.getElem?_append_right (by simp; omega)]
  have : j - List.length [Gate.input (d + 1), Gate.const b, Gate.mul 1 0, Gate.const a,
      Gate.add 3 2, Gate.input 0, Gate.const 0] = 4 * q + r := by simp; omega
  rw [this]
  exact (pr1e_blocks w).2 q r hq hr
theorem pr1e_get_sfx {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) (s j : ℕ) (hj : j = 4 * d + 7 + s) :
    (partGates w a b c)[j]? =
      [Gate.const (-1 / 2), Gate.mul (4 * d + 7) 5, Gate.const (-1), Gate.mul (4 * d + 9) (4 * d + 6),
        Gate.const (-2), Gate.mul (4 * d + 11) 5, Gate.const 1, Gate.add (4 * d + 13) (4 * d + 10),
        Gate.add (4 * d + 14) (4 * d + 12), Gate.const c, Gate.mul (4 * d + 16) 4,
        Gate.mul (4 * d + 17) (4 * d + 15), Gate.add (4 * d + 8) (4 * d + 6),
        Gate.add (4 * d + 19) (4 * d + 18)][s]? := by
  rw [pr1e_gates_eq, List.getElem?_append_right (by
      rw [List.length_append, (pr1e_blocks w).1]; simp; omega)]
  congr 1
  rw [List.length_append, (pr1e_blocks w).1]; simp; omega
theorem pr1e_blockval {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) (inp : ℕ → ℝ) (q : ℕ) (hq : q ≤ d) :
    ((⟨d + 2, partGates w a b c, [4 * d + 20]⟩ : Circuit).values inp).getD (6 + 4 * q) 0 =
      ∑ i ∈ Finset.range q,
        (((if h : i < d then ((w ⟨i, h⟩ : ℤ) : ℚ) else 0 : ℚ) : ℝ) * inp (i + 1)) := by
  set C : Circuit := ⟨d + 2, partGates w a b c, [4 * d + 20]⟩ with hC
  have hv : ∀ j g, (partGates w a b c)[j]? = some g → (∀ x ∈ g.args, x < j) →
      (C.values inp).getD j 0 = g.eval inp (C.values inp) :=
    fun j g hg ha => pr1e_vstep C inp j g hg ha
  induction q with
  | zero =>
    have e := hv 6 (Gate.const 0) (by rw [pr1e_get_pre w a b c 6 (by norm_num)]; rfl)
      (by simp [Gate.args])
    simpa [Gate.eval] using e
  | succ q ih =>
    have hq' : q < d := by omega
    have e10 := hv (6 + 4 * (q + 1)) (Gate.add (6 + 4 * q) (7 + 4 * q + 2))
      (by rw [pr1e_get_blk w a b c q 3 hq' (by norm_num) _ (by omega)]; rfl)
      (by simp [Gate.args]; try omega)
    have e9 := hv (7 + 4 * q + 2) (Gate.mul (7 + 4 * q + 1) (7 + 4 * q))
      (by rw [pr1e_get_blk w a b c q 2 hq' (by norm_num) _ (by omega)]; rfl)
      (by simp [Gate.args])
    have e8 := hv (7 + 4 * q + 1)
      (Gate.const (if h : q < d then ((w ⟨q, h⟩ : ℤ) : ℚ) else 0))
      (by rw [pr1e_get_blk w a b c q 1 hq' (by norm_num) _ (by omega)]; rfl)
      (by simp [Gate.args])
    have e7 := hv (7 + 4 * q) (Gate.input (q + 1))
      (by rw [pr1e_get_blk w a b c q 0 hq' (by norm_num) _ (by omega)]; rfl)
      (by simp [Gate.args])
    simp only [Gate.eval] at e10 e9 e8 e7
    rw [e10, e9, e8, e7, ih (by omega), Finset.sum_range_succ]
theorem pr1e_eval {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) (inp : ℕ → ℝ) :
    ((⟨d + 2, partGates w a b c, [4 * d + 20]⟩ : Circuit).values inp).getD (4 * d + 20) 0 =
      -(1 / 2) * inp 0 + (∑ i ∈ Finset.range d,
          (((if h : i < d then ((w ⟨i, h⟩ : ℤ) : ℚ) else 0 : ℚ) : ℝ) * inp (i + 1))) +
        (c : ℝ) * ((a : ℝ) + (b : ℝ) * inp (d + 1)) *
          (1 - (∑ i ∈ Finset.range d,
          (((if h : i < d then ((w ⟨i, h⟩ : ℤ) : ℚ) else 0 : ℚ) : ℝ) * inp (i + 1))) - 2 * inp 0) := by
  set C : Circuit := ⟨d + 2, partGates w a b c, [4 * d + 20]⟩ with hC
  have hv : ∀ j g, (partGates w a b c)[j]? = some g → (∀ x ∈ g.args, x < j) →
      (C.values inp).getD j 0 = g.eval inp (C.values inp) :=
    fun j g hg ha => pr1e_vstep C inp j g hg ha
  have hS := pr1e_blockval w a b c inp d le_rfl
  rw [show 6 + 4 * d = 4 * d + 6 by ring] at hS
  have p0 := hv 0 (Gate.input (d + 1)) (by rw [pr1e_get_pre w a b c 0 (by norm_num)]; rfl)
    (by simp [Gate.args])
  have p1 := hv 1 (Gate.const b) (by rw [pr1e_get_pre w a b c 1 (by norm_num)]; rfl)
    (by simp [Gate.args])
  have p2 := hv 2 (Gate.mul 1 0) (by rw [pr1e_get_pre w a b c 2 (by norm_num)]; rfl)
    (by simp [Gate.args])
  have p3 := hv 3 (Gate.const a) (by rw [pr1e_get_pre w a b c 3 (by norm_num)]; rfl)
    (by simp [Gate.args])
  have p4 := hv 4 (Gate.add 3 2) (by rw [pr1e_get_pre w a b c 4 (by norm_num)]; rfl)
    (by simp [Gate.args])
  have p5 := hv 5 (Gate.input 0) (by rw [pr1e_get_pre w a b c 5 (by norm_num)]; rfl)
    (by simp [Gate.args])
  have f7 := hv (4 * d + 7) (Gate.const (-1 / 2))
    (by rw [pr1e_get_sfx w a b c 0 _ (by omega)]; rfl) (by simp [Gate.args])
  have f8 := hv (4 * d + 8) (Gate.mul (4 * d + 7) 5)
    (by rw [pr1e_get_sfx w a b c 1 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
  have f9 := hv (4 * d + 9) (Gate.const (-1))
    (by rw [pr1e_get_sfx w a b c 2 _ (by omega)]; rfl) (by simp [Gate.args])
  have f10 := hv (4 * d + 10) (Gate.mul (4 * d + 9) (4 * d + 6))
    (by rw [pr1e_get_sfx w a b c 3 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
  have f11 := hv (4 * d + 11) (Gate.const (-2))
    (by rw [pr1e_get_sfx w a b c 4 _ (by omega)]; rfl) (by simp [Gate.args])
  have f12 := hv (4 * d + 12) (Gate.mul (4 * d + 11) 5)
    (by rw [pr1e_get_sfx w a b c 5 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
  have f13 := hv (4 * d + 13) (Gate.const 1)
    (by rw [pr1e_get_sfx w a b c 6 _ (by omega)]; rfl) (by simp [Gate.args])
  have f14 := hv (4 * d + 14) (Gate.add (4 * d + 13) (4 * d + 10))
    (by rw [pr1e_get_sfx w a b c 7 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
  have f15 := hv (4 * d + 15) (Gate.add (4 * d + 14) (4 * d + 12))
    (by rw [pr1e_get_sfx w a b c 8 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
  have f16 := hv (4 * d + 16) (Gate.const c)
    (by rw [pr1e_get_sfx w a b c 9 _ (by omega)]; rfl) (by simp [Gate.args])
  have f17 := hv (4 * d + 17) (Gate.mul (4 * d + 16) 4)
    (by rw [pr1e_get_sfx w a b c 10 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
  have f18 := hv (4 * d + 18) (Gate.mul (4 * d + 17) (4 * d + 15))
    (by rw [pr1e_get_sfx w a b c 11 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
  have f19 := hv (4 * d + 19) (Gate.add (4 * d + 8) (4 * d + 6))
    (by rw [pr1e_get_sfx w a b c 12 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
  have f20 := hv (4 * d + 20) (Gate.add (4 * d + 19) (4 * d + 18))
    (by rw [pr1e_get_sfx w a b c 13 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
  simp only [Gate.eval] at p0 p1 p2 p3 p4 p5 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  rw [f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, hS, p4, p3, p2, p1, p0, p5]
  push_cast
  ring
theorem partInst_util {d : ℕ} (w : Fin d → ℤ) (flip : Bool) (x : Fin (d + 1) → ℝ) (y : ℝ) :
    (partInst w flip).util x y = partU w x (if flip then 1 - y else y) := by
  have key := pr1e_eval w (if flip then 1 else 0) (if flip then -1 else 1)
    (1 / (3 * (1 + wnorm1Q w)))
    (fun k => if h : k < d + 1 then x ⟨k, h⟩ else if k = d + 1 then y else 0)
  change ((⟨d + 2, partGates w (if flip then 1 else 0) (if flip then -1 else 1)
    (1 / (3 * (1 + wnorm1Q w))), [4 * d + 20]⟩ : Circuit).values
      (fun k => if h : k < d + 1 then x ⟨k, h⟩ else if k = d + 1 then y else 0)).getD
      ([4 * d + 20].getD 0 0) 0 = _
  rw [show [4 * d + 20].getD 0 0 = 4 * d + 20 from rfl, key]
  have hsum : ∑ i ∈ Finset.range d,
      (((if h : i < d then ((w ⟨i, h⟩ : ℤ) : ℚ) else 0 : ℚ) : ℝ) *
        (fun k => if h : k < d + 1 then x ⟨k, h⟩ else if k = d + 1 then y else 0) (i + 1)) =
      wz w x := by
    rw [Finset.sum_range]
    unfold wz
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dif_pos i.isLt, dif_pos (show i.val + 1 < d + 1 by omega)]
    push_cast
    rfl
  have hwn : ((1 / (3 * (1 + wnorm1Q w)) : ℚ) : ℝ) = 1 / (3 * (1 + wnorm1 w)) := by
    unfold wnorm1Q wnorm1; push_cast; rfl
  rw [hsum, hwn]
  have h0 : (if h : 0 < d + 1 then x ⟨0, h⟩ else if 0 = d + 1 then y else 0) = x 0 :=
    dif_pos (Nat.zero_lt_succ d)
  have hy : (if h : d + 1 < d + 1 then x ⟨d + 1, h⟩ else if d + 1 = d + 1 then y else 0) = y := by
    rw [dif_neg (Nat.lt_irrefl _), if_pos rfl]
  simp only [h0, hy]
  unfold partU partUtilde partDelta
  cases flip <;> simp only [Bool.false_eq_true, if_true, if_false, Rat.cast_one, Rat.cast_zero,
    Rat.cast_neg, lt_self_iff_false, ↓reduceDIte, ↓reduceIte] <;> ring
theorem pr1e_row0 {d : ℕ} (w : Fin d → ℤ) (x : Fin (d + 1) → ℝ) (r : Fin (2 * d + 3))
    (hr : r.val = 0) : ∑ k, (partA w r k : ℝ) * x k = -x 0 := by
  rw [Fin.sum_univ_succ]
  simp [partA, hr]
theorem pr1e_row1 {d : ℕ} (w : Fin d → ℤ) (x : Fin (d + 1) → ℝ) (r : Fin (2 * d + 3))
    (hr : r.val = 1) : ∑ k, (partA w r k : ℝ) * x k = x 0 := by
  rw [Fin.sum_univ_succ]
  simp [partA, hr]
theorem pr1e_rowL {d : ℕ} (w : Fin d → ℤ) (x : Fin (d + 1) → ℝ) (r : Fin (2 * d + 3))
    (hr : r.val = 2 * d + 2) : ∑ k, (partA w r k : ℝ) * x k = x 0 + wz w x := by
  rw [Fin.sum_univ_succ]
  have hA0 : partA w r 0 = 1 := by
    unfold partA; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  have hAs : ∀ i : Fin d, partA w r i.succ = ((w i : ℤ) : ℚ) := by
    intro i; unfold partA
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      dif_neg (by simp)]
    simp
  simp only [hA0, hAs]
  unfold wz
  push_cast
  ring
theorem pr1e_rowM {d : ℕ} (w : Fin d → ℤ) (x : Fin (d + 1) → ℝ) (r : Fin (2 * d + 3))
    (j : Fin d) (e : ℕ) (he : e < 2) (hr : r.val = 2 + 2 * j.val + e) :
    ∑ k, (partA w r k : ℝ) * x k = x 0 + (if e = 0 then 1 else -1) * x j.succ := by
  rw [Fin.sum_univ_succ]
  have h1 : (r.val - 2) / 2 = j.val := by omega
  have h2 : (r.val - 2) % 2 = e := by omega
  have hA0 : partA w r 0 = 1 := by
    unfold partA; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp
  have hAs : ∀ i : Fin d, partA w r i.succ = if i = j then (if e = 0 then 1 else -1) else 0 := by
    intro i; unfold partA
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), h1, h2]
    simp [Fin.ext_iff]
  simp only [hA0, hAs]
  rw [Finset.sum_eq_single j]
  · split_ifs <;> simp_all
  · intro b _ hb; simp [hb]
  · simp
theorem partInst_X {d : ℕ} (w : Fin d → ℤ) (flip : Bool) : (partInst w flip).X = partX w := by
  ext v
  change (∀ r, ∑ k, (partA w r k : ℝ) * v k ≤ ((partB r : ℚ) : ℝ)) ↔ v ∈ partX w
  have hB : ∀ r : Fin (2 * d + 3), ((partB r : ℚ) : ℝ) = if r.val = 0 then 0 else 1 := by
    intro r; unfold partB; split_ifs <;> simp
  simp only [hB]
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩
    have h1 := h ⟨1, by omega⟩
    have hL := h ⟨2 * d + 2, by omega⟩
    rw [pr1e_row0 w v _ rfl] at h0
    rw [pr1e_row1 w v _ rfl] at h1
    rw [pr1e_rowL w v _ rfl] at hL
    simp only [if_true, show (1 : ℕ) ≠ 0 by omega, show 2 * d + 2 ≠ 0 by omega, if_false]
      at h0 h1 hL
    refine ⟨by linarith, by linarith, fun i => ?_, by linarith⟩
    have hp := h ⟨2 + 2 * i.val + 0, by omega⟩
    have hm := h ⟨2 + 2 * i.val + 1, by omega⟩
    rw [pr1e_rowM w v _ i 0 (by norm_num) rfl] at hp
    rw [pr1e_rowM w v _ i 1 (by norm_num) rfl] at hm
    simp only [show 2 + 2 * i.val + 0 ≠ 0 by omega, show 2 + 2 * i.val + 1 ≠ 0 by omega,
      if_false, if_true, show (1 : ℕ) ≠ 0 by omega] at hp hm
    rw [abs_le]; constructor <;> linarith
  · rintro ⟨h0, h1, hz, hL⟩ r
    by_cases r0 : r.val = 0
    · rw [pr1e_row0 w v r r0, if_pos r0]; linarith
    rw [if_neg r0]
    by_cases r1 : r.val = 1
    · rw [pr1e_row1 w v r r1]; linarith
    by_cases rL : r.val = 2 * d + 2
    · rw [pr1e_rowL w v r rL]; linarith
    have hj : (r.val - 2) / 2 < d := by have := r.isLt; omega
    have he : (r.val - 2) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rw [pr1e_rowM w v r ⟨(r.val - 2) / 2, hj⟩ ((r.val - 2) % 2) he (by simp; omega)]
    have := hz ⟨(r.val - 2) / 2, hj⟩
    rw [abs_le] at this
    split_ifs <;> linarith
theorem pr1e_wf_gate {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) (i : ℕ) (g : Gate)
    (hg : (partGates w a b c)[i]? = some g) :
    (∀ k, g = Gate.input k → k < d + 2) ∧ ∀ x ∈ g.args, x < i := by
  have hi := (List.getElem?_eq_some_iff.1 hg).1
  rw [pr1e_len] at hi
  by_cases h7 : i < 7
  · rw [pr1e_get_pre w a b c i h7] at hg
    interval_cases i <;> simp at hg <;> subst hg <;> simp [Gate.args]
  by_cases hb : i < 4 * d + 7
  · obtain ⟨q, r, hq, hr, rfl⟩ : ∃ q r, q < d ∧ r < 4 ∧ i = 7 + 4 * q + r :=
      ⟨(i - 7) / 4, (i - 7) % 4, by omega, by omega, by omega⟩
    rw [pr1e_get_blk w a b c q r hq hr _ rfl] at hg
    interval_cases r <;> simp at hg <;> subst hg <;> simp [Gate.args] <;> omega
  · obtain ⟨s, hs, rfl⟩ : ∃ s, s < 14 ∧ i = 4 * d + 7 + s :=
      ⟨i - (4 * d + 7), by omega, by omega⟩
    rw [pr1e_get_sfx w a b c s _ rfl] at hg
    interval_cases s <;> simp at hg <;> subst hg <;> simp [Gate.args] <;> omega
theorem pr1e_hasShape {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) :
    (⟨d + 2, partGates w a b c, [4 * d + 20]⟩ : Circuit).HasShape (d + 1 + 1) 1 := by
  refine ⟨⟨fun i h => ?_, ?_⟩, rfl, rfl⟩
  · have hg : (partGates w a b c)[i]? = some (partGates w a b c)[i] :=
      List.getElem?_eq_getElem h
    exact pr1e_wf_gate w a b c i _ hg
  · intro o ho
    simp only [List.mem_singleton] at ho
    subst ho
    change 4 * d + 20 < (partGates w a b c).length
    rw [pr1e_len]; omega
theorem pr1e_sconst (C : Circuit) (j : ℕ) (q : ℚ) (h : C.gates[j]? = some (Gate.const q)) :
    C.supports.getD j ∅ = ∅ := by
  rw [pr1e_sstep C j _ h (by simp [Gate.args])]
  simp [Gate.supp]
theorem pr1e_sblock {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) (q : ℕ) (hq : q ≤ d) :
    ∀ k ∈ (⟨d + 2, partGates w a b c, [4 * d + 20]⟩ : Circuit).supports.getD (6 + 4 * q) ∅,
      k < d + 1 := by
  set C : Circuit := ⟨d + 2, partGates w a b c, [4 * d + 20]⟩ with hC
  have hs : ∀ j g, (partGates w a b c)[j]? = some g → (∀ x ∈ g.args, x < j) →
      C.supports.getD j ∅ = g.supp C.supports :=
    fun j g hg ha => pr1e_sstep C j g hg ha
  induction q with
  | zero =>
    rw [pr1e_sconst C 6 0 (by rw [show C.gates = partGates w a b c from rfl,
      pr1e_get_pre w a b c 6 (by norm_num)]; rfl)]
    simp
  | succ q ih =>
    have hq' : q < d := by omega
    have e10 := hs (6 + 4 * (q + 1)) (Gate.add (6 + 4 * q) (7 + 4 * q + 2))
      (by rw [pr1e_get_blk w a b c q 3 hq' (by norm_num) _ (by omega)]; rfl)
      (by simp [Gate.args]; try omega)
    have e9 := hs (7 + 4 * q + 2) (Gate.mul (7 + 4 * q + 1) (7 + 4 * q))
      (by rw [pr1e_get_blk w a b c q 2 hq' (by norm_num) _ (by omega)]; rfl)
      (by simp [Gate.args])
    have e8 := pr1e_sconst C (7 + 4 * q + 1) (if h : q < d then ((w ⟨q, h⟩ : ℤ) : ℚ) else 0)
      (by rw [show C.gates = partGates w a b c from rfl,
        pr1e_get_blk w a b c q 1 hq' (by norm_num) _ (by omega)]; rfl)
    have e7 := hs (7 + 4 * q) (Gate.input (q + 1))
      (by rw [pr1e_get_blk w a b c q 0 hq' (by norm_num) _ (by omega)]; rfl)
      (by simp [Gate.args])
    simp only [Gate.supp, Gate.args, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, Finset.union_empty] at e10 e9 e7
    intro k hk
    rw [e10, e9, e8, e7] at hk
    simp only [Finset.mem_union, Finset.notMem_empty, Finset.mem_singleton, false_or] at hk
    rcases hk with hk | hk
    · exact ih (by omega) k hk
    · omega
theorem pr1e_multilinear {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) :
    (⟨d + 2, partGates w a b c, [4 * d + 20]⟩ : Circuit).IsMultilinear
      (fun k => if k < d + 1 then 0 else 1) := by
  set C : Circuit := ⟨d + 2, partGates w a b c, [4 * d + 20]⟩ with hC
  have hgC : C.gates = partGates w a b c := rfl
  have hs : ∀ j g, (partGates w a b c)[j]? = some g → (∀ x ∈ g.args, x < j) →
      C.supports.getD j ∅ = g.supp C.supports :=
    fun j g hg ha => pr1e_sstep C j g hg ha
  have sA : ∀ k ∈ C.supports.getD (4 * d + 17) ∅, k = d + 1 := by
    have f17 := hs (4 * d + 17) (Gate.mul (4 * d + 16) 4)
      (by rw [pr1e_get_sfx w a b c 10 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
    have f16 := pr1e_sconst C (4 * d + 16) c
      (by rw [hgC, pr1e_get_sfx w a b c 9 _ (by omega)]; rfl)
    have p4 := hs 4 (Gate.add 3 2) (by rw [pr1e_get_pre w a b c 4 (by norm_num)]; rfl)
      (by simp [Gate.args])
    have p3 := pr1e_sconst C 3 a (by rw [hgC, pr1e_get_pre w a b c 3 (by norm_num)]; rfl)
    have p2 := hs 2 (Gate.mul 1 0) (by rw [pr1e_get_pre w a b c 2 (by norm_num)]; rfl)
      (by simp [Gate.args])
    have p1 := pr1e_sconst C 1 b (by rw [hgC, pr1e_get_pre w a b c 1 (by norm_num)]; rfl)
    have p0 := hs 0 (Gate.input (d + 1)) (by rw [pr1e_get_pre w a b c 0 (by norm_num)]; rfl)
      (by simp [Gate.args])
    simp only [Gate.supp, Gate.args, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, Finset.union_empty] at f17 p4 p2 p0
    intro k hk
    rw [f17, f16, p4, p3, p2, p1, p0] at hk
    simpa using hk
  have sB : ∀ k ∈ C.supports.getD (4 * d + 15) ∅, k < d + 1 := by
    have f15 := hs (4 * d + 15) (Gate.add (4 * d + 14) (4 * d + 12))
      (by rw [pr1e_get_sfx w a b c 8 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
    have f14 := hs (4 * d + 14) (Gate.add (4 * d + 13) (4 * d + 10))
      (by rw [pr1e_get_sfx w a b c 7 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
    have f13 := pr1e_sconst C (4 * d + 13) 1
      (by rw [hgC, pr1e_get_sfx w a b c 6 _ (by omega)]; rfl)
    have f12 := hs (4 * d + 12) (Gate.mul (4 * d + 11) 5)
      (by rw [pr1e_get_sfx w a b c 5 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
    have f11 := pr1e_sconst C (4 * d + 11) (-2)
      (by rw [hgC, pr1e_get_sfx w a b c 4 _ (by omega)]; rfl)
    have f10 := hs (4 * d + 10) (Gate.mul (4 * d + 9) (4 * d + 6))
      (by rw [pr1e_get_sfx w a b c 3 _ (by omega)]; rfl) (by simp [Gate.args]; try omega)
    have f9 := pr1e_sconst C (4 * d + 9) (-1)
      (by rw [hgC, pr1e_get_sfx w a b c 2 _ (by omega)]; rfl)
    have p5 := hs 5 (Gate.input 0) (by rw [pr1e_get_pre w a b c 5 (by norm_num)]; rfl)
      (by simp [Gate.args])
    have hS := pr1e_sblock w a b c d le_rfl
    rw [show 6 + 4 * d = 4 * d + 6 by ring] at hS
    simp only [Gate.supp, Gate.args, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, Finset.union_empty] at f15 f14 f12 f10 p5
    intro k hk
    rw [f15, f14, f13, f12, f11, f10, f9, p5] at hk
    simp only [Finset.mem_union, Finset.notMem_empty, Finset.mem_singleton, false_or] at hk
    rcases hk with hk | hk
    · exact hS k hk
    · omega
  have hmc : ∀ x y q, C.gates[x]? = some (Gate.const q) →
      Disjoint ((C.supports.getD x ∅).image (fun k => if k < d + 1 then 0 else 1))
        ((C.supports.getD y ∅).image (fun k => if k < d + 1 then 0 else 1)) := by
    intro x y q h
    rw [pr1e_sconst C x q h]
    simp
  intro i h
  have hg : C.gates[i]? = some C.gates[i] := List.getElem?_eq_getElem h
  generalize C.gates[i] = g at hg ⊢
  rw [hgC] at hg
  have hi := (List.getElem?_eq_some_iff.1 hg).1
  rw [pr1e_len] at hi
  by_cases h7 : i < 7
  · rw [pr1e_get_pre w a b c i h7] at hg
    interval_cases i <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hg <;> subst hg <;>
      first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr (Or.inl ⟨_, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      | skip
    exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl,
      hmc 1 0 b (by rw [hgC, pr1e_get_pre w a b c 1 (by norm_num)]; rfl)⟩))
  by_cases hb : i < 4 * d + 7
  · obtain ⟨q, r, hq, hr, rfl⟩ : ∃ q r, q < d ∧ r < 4 ∧ i = 7 + 4 * q + r :=
      ⟨(i - 7) / 4, (i - 7) % 4, by omega, by omega, by omega⟩
    rw [pr1e_get_blk w a b c q r hq hr _ rfl] at hg
    interval_cases r <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hg <;> subst hg <;>
      first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr (Or.inl ⟨_, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      | skip
    exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl,
      hmc _ _ _ (by rw [hgC, pr1e_get_blk w a b c q 1 hq (by norm_num) _ (by omega)]; rfl)⟩))
  · obtain ⟨s, hs, rfl⟩ : ∃ s, s < 14 ∧ i = 4 * d + 7 + s :=
      ⟨i - (4 * d + 7), by omega, by omega⟩
    rw [pr1e_get_sfx w a b c s _ rfl] at hg
    interval_cases s <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hg <;> subst hg <;>
      first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr (Or.inl ⟨_, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      | skip
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl,
        hmc _ _ _ (by rw [hgC, pr1e_get_sfx w a b c 0 _ (by omega)]; rfl)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl,
        hmc _ _ _ (by rw [hgC, pr1e_get_sfx w a b c 2 _ (by omega)]; rfl)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl,
        hmc _ _ _ (by rw [hgC, pr1e_get_sfx w a b c 4 _ (by omega)]; rfl)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl,
        hmc _ _ _ (by rw [hgC, pr1e_get_sfx w a b c 9 _ (by omega)]; rfl)⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨_, _, rfl, ?_⟩))
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_image] at hu1 hu2
      obtain ⟨k1, hk1, rfl⟩ := hu1
      obtain ⟨k2, hk2, he⟩ := hu2
      have e1 := sA k1 hk1
      have e2 := sB k2 hk2
      subst e1
      rw [if_pos e2, if_neg (Nat.lt_irrefl _)] at he
      exact absurd he (by norm_num)
theorem partInst_valid {d : ℕ} (w : Fin d → ℤ) (flip : Bool) : (partInst w flip).Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partInst_X]
    refine ⟨(fun _ => (0 : ℝ) : Fin (d + 1) → ℝ), le_rfl, zero_le_one, fun i => by simp, ?_⟩
    simp [wz]
  · rw [partInst_X]
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun v hv => ?_⟩
    obtain ⟨h0, h1, hz, -⟩ := hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · rw [Real.norm_eq_abs]; linarith [hz i]
  · exact pr1e_hasShape w _ _ _
  · exact pr1e_multilinear w _ _ _
end ProperEqExtensive.PartRed
open Filter Topology
namespace ProperEqExtensive.PartRed
open ProperEqExtensive
theorem pr1m_ext_finite {n m : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    (Set.extremePoints ℝ {x : Fin n → ℝ | ∀ r, ∑ k, A r k * x k ≤ b r}).Finite := by
  let act : (Fin n → ℝ) → Set (Fin m) := fun x => {r | ∑ k, A r k * x k = b r}
  refine Set.Finite.of_finite_image (f := act) (Set.toFinite _) ?_
  intro x hx y hy hxy
  by_contra hne
  set v := x - y with hv
  have hlin : ∀ r (c : ℝ), ∑ k, A r k * (x + c • v) k
      = ∑ k, A r k * x k + c * ∑ k, A r k * v k := by
    intro r c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hx1 := (mem_extremePoints.1 hx).1
  have hy1 := (mem_extremePoints.1 hy).1
  have hev : ∀ r, ∀ᶠ c in 𝓝 (0:ℝ), ∑ k, A r k * (x + c • v) k ≤ b r ∧
      ∑ k, A r k * (x + (-c) • v) k ≤ b r := by
    intro r
    by_cases hr : ∑ k, A r k * x k = b r
    · have hry : ∑ k, A r k * y k = b r := by
        have : r ∈ act y := hxy ▸ hr
        exact this
      have hv0 : ∑ k, A r k * v k = 0 := by
        simp only [hv, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hr, hry, sub_self]
      exact Filter.Eventually.of_forall fun c => by
        rw [hlin, hlin, hv0]; constructor <;> linarith
    · have hlt : ∑ k, A r k * x k < b r := lt_of_le_of_ne (hx1 r) hr
      have h1 : Tendsto (fun c : ℝ => ∑ k, A r k * x k + c * ∑ k, A r k * v k) (𝓝 0)
          (𝓝 (∑ k, A r k * x k)) := by
        have := ((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0:ℝ)
          (f := fun c : ℝ => ∑ k, A r k * x k + c * ∑ k, A r k * v k))
        simpa using this
      have h2 : Tendsto (fun c : ℝ => ∑ k, A r k * x k + (-c) * ∑ k, A r k * v k) (𝓝 0)
          (𝓝 (∑ k, A r k * x k)) := by
        have := ((continuous_const.add (continuous_neg.mul continuous_const)).tendsto (0:ℝ)
          (f := fun c : ℝ => ∑ k, A r k * x k + (-c) * ∑ k, A r k * v k))
        simpa using this
      filter_upwards [h1.eventually_lt_const hlt, h2.eventually_lt_const hlt] with c hc1 hc2
      rw [hlin, hlin]
      exact ⟨hc1.le, hc2.le⟩
  have hall := Filter.eventually_all.2 hev
  obtain ⟨c, hc, hcpos⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  have hseg : x ∈ openSegment ℝ (x + (-c) • v) (x + c • v) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hm := ((mem_extremePoints.1 hx).2 _ (fun r => (hc r).2) _ (fun r => (hc r).1) hseg).2
  have : c • v = 0 := by
    have := congrArg (fun z => z - x) hm
    simpa using this
  rcases smul_eq_zero.1 this with h | h
  · exact (ne_of_gt hcpos) h
  · exact hne (sub_eq_zero.1 h)
open Classical in
theorem pr1m_expUtil_relabel {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G G' : NFGame ι S) (σ : ∀ i, S i ≃ S i)
    (hu : ∀ i s, G.u i s = G'.u i (fun j => σ j (s j)))
    (i : ι) (π : ∀ j, S j → ℝ) :
    G.expUtil i π = G'.expUtil i (fun j => π j ∘ (σ j).symm) := by
  unfold NFGame.expUtil
  exact Fintype.sum_equiv (Equiv.piCongrRight σ) _ _ (fun s => by simp [Equiv.piCongrRight, hu]; left; rfl)
open Classical in
theorem pr1m_update_relabel {ι : Type} {S : ι → Type}
    (σ : ∀ i, S i ≃ S i) (i : ι) (a : S i) (π : ∀ j, S j → ℝ) :
    (fun j => (Function.update π i (pureMixed a)) j ∘ (σ j).symm) =
      Function.update (fun j => π j ∘ (σ j).symm) i (pureMixed (σ i a)) := by
  funext j
  by_cases h : j = i
  · subst h
    funext b
    simp only [Function.update_self, Function.comp_apply, pureMixed]
    congr 1
    exact propext (Equiv.symm_apply_eq _)
  · simp [Function.update_of_ne h]
open Classical in
theorem pr1m_devUtil_relabel {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G G' : NFGame ι S) (σ : ∀ i, S i ≃ S i)
    (hu : ∀ i s, G.u i s = G'.u i (fun j => σ j (s j)))
    (i : ι) (a : S i) (π : ∀ j, S j → ℝ) :
    G.devUtil i a π = G'.devUtil i (σ i a) (fun j => π j ∘ (σ j).symm) := by
  unfold NFGame.devUtil
  rw [pr1m_expUtil_relabel G G' σ hu, pr1m_update_relabel]
theorem pr1m_eps_relabel {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G G' : NFGame ι S) (σ : ∀ i, S i ≃ S i)
    (hu : ∀ i s, G.u i s = G'.u i (fun j => σ j (s j)))
    (ε : ℝ) (π : ∀ j, S j → ℝ) (h : G.IsEpsProperEq ε π) :
    G'.IsEpsProperEq ε (fun j => π j ∘ (σ j).symm) := by
  intro i
  obtain ⟨⟨hpos, hsum⟩, hcond⟩ := h i
  refine ⟨⟨fun a => hpos _, ?_⟩, ?_⟩
  · simp only [Function.comp_apply]
    rw [(σ i).symm.sum_comp (π i)]; exact hsum
  · intro a a' hlt
    have e1 := pr1m_devUtil_relabel G G' σ hu i ((σ i).symm a) π
    have e2 := pr1m_devUtil_relabel G G' σ hu i ((σ i).symm a') π
    simp only [Equiv.apply_symm_apply] at e1 e2
    have := hcond ((σ i).symm a) ((σ i).symm a') (by rw [e1, e2]; exact hlt)
    simpa using this
theorem pr1m_lim1 (a ε : ℕ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L))
    (hε : Tendsto ε atTop (𝓝 0)) (hlo : ∀ᶠ t in atTop, 1 - ε t ≤ a t) (hhi : ∀ t, a t ≤ 1) :
    L = 1 := by
  apply le_antisymm
  · exact le_of_tendsto' ha hhi
  · have h1 : Tendsto (fun t => 1 - ε t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hε
    exact le_of_tendsto_of_tendsto h1 ha hlo
theorem pr1m_lim0 (a ε : ℕ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L))
    (hε : Tendsto ε atTop (𝓝 0)) (hhi : ∀ᶠ t in atTop, a t ≤ ε t) (hlo : ∀ t, 0 ≤ a t) :
    L = 0 := by
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto ha hε hhi
  · exact ge_of_tendsto' ha hlo
def pr1m_ev (s : Fin 1 → ℝ) : ℝ := s 0
theorem pr1m_ev_sum {α : Type} (t : Finset α) (c : α → ℝ) (f : α → Fin 1 → ℝ) :
    pr1m_ev (∑ a ∈ t, c a • f a) = ∑ a ∈ t, c a * pr1m_ev (f a) := by
  simp [pr1m_ev, Finset.sum_apply]
theorem pr1m_memV1 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (s : Fin 1 → ℝ) :
    s ∈ (partGame w V0).V 1 ↔ s = (fun _ => 0) ∨ s = (fun _ => 1) := by
  show s ∈ (({fun _ => 0, fun _ => 1}) : Finset (Fin 1 → ℝ)) ↔ _
  simp
noncomputable def pr1m_perm (flip : Bool) : (Fin 1 → ℝ) ≃ (Fin 1 → ℝ) :=
  if flip then Function.Involutive.toPerm (fun s k => 1 - s k) (by intro s; funext k; simp)
  else Equiv.refl _
theorem pr1m_perm_apply (flip : Bool) (s : Fin 1 → ℝ) :
    pr1m_perm flip s = fun k => if flip then 1 - s k else s k := by
  cases flip <;> rfl
theorem pr1m_perm_mem {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (flip : Bool)
    (s : Fin 1 → ℝ) : s ∈ (partGame w V0).V 1 ↔ pr1m_perm flip s ∈ (partGame w V0).V 1 := by
  rw [pr1m_memV1, pr1m_memV1, pr1m_perm_apply]
  cases flip
  · simp
  · simp only [if_true]
    constructor
    · rintro (h | h) <;> subst h
      · right; funext k; simp
      · left; funext k; simp
    · rintro (h | h)
      · right; funext k; have : 1 - s k = 0 := congrFun h k
        show s k = 1; linarith
      · left; funext k; have : 1 - s k = 1 := congrFun h k
        show s k = 0; linarith
noncomputable def pr1m_sig {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (flip : Bool) :
    ∀ i : Fin 2, ↥((partGame w V0).V i) ≃ ↥((partGame w V0).V i) :=
  Fin.cases (Equiv.refl _) (fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact Equiv.subtypeEquiv (pr1m_perm flip) (pr1m_perm_mem w V0 flip))
theorem pr1m_sig0 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (flip : Bool)
    (s : ↥((partGame w V0).V 0)) : pr1m_sig w V0 flip 0 s = s := rfl
theorem pr1m_sig1 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (flip : Bool)
    (s : ↥((partGame w V0).V 1)) :
    pr1m_ev (pr1m_sig w V0 flip 1 s).1 =
      if flip then 1 - pr1m_ev s.1 else pr1m_ev s.1 := by
  cases flip <;> rfl
theorem pr1m_hu {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (flip : Bool)
    (i : Fin 2) (s : ∀ j, ↥((partGame w V0).V j)) :
    ((partInst w flip).game V0).toNF.u i s =
      (partGame w V0).toNF.u i (fun j => pr1m_sig w V0 flip j (s j)) := by
  show (partInst w flip).util ((s 0).1 : Fin (d + 1) → ℝ) (pr1m_ev (s 1).1) =
    partU w ((pr1m_sig w V0 flip 0 (s 0)).1 : Fin (d + 1) → ℝ)
      (pr1m_ev (pr1m_sig w V0 flip 1 (s 1)).1)
  refine (partInst_util w flip _ _).trans ?_
  rw [pr1m_sig1 w V0 flip (s 1)]
  rfl
theorem pr1m_expect1 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (π : ∀ i, ↥((partGame w V0).V i) → ℝ) :
    partY ((partGame w V0).expect π) =
      ∑ s : ↥((partGame w V0).V 1), π 1 s * pr1m_ev s.1 := by
  exact pr1m_ev_sum Finset.univ (π 1) (fun s => s.1)
theorem pr1m_p2 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (flip : Bool)
    (π : ∀ i, ↥((partGame w V0).V i) → ℝ) :
    (partInst w flip).p2 (((partInst w flip).game V0).expect π) =
      ∑ s : ↥((partGame w V0).V 1), π 1 s * pr1m_ev s.1 := by
  exact pr1m_ev_sum Finset.univ (π 1) (fun s => s.1)
theorem pr1m_bounds {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (p : ↥((partGame w V0).V 1) → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
    0 ≤ ∑ s : ↥((partGame w V0).V 1), p s * pr1m_ev s.1 ∧
      ∑ s : ↥((partGame w V0).V 1), p s * pr1m_ev s.1 ≤ 1 := by
  have h01 : ∀ s : ↥((partGame w V0).V 1), 0 ≤ pr1m_ev s.1 ∧ pr1m_ev s.1 ≤ 1 := by
    intro s
    rcases (pr1m_memV1 w V0 s.1).1 s.2 with h | h <;> simp [pr1m_ev, h]
  constructor
  · exact Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (h01 s).1
  · calc ∑ s : ↥((partGame w V0).V 1), p s * pr1m_ev s.1
        ≤ ∑ s : ↥((partGame w V0).V 1), p s :=
          Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (hp s) (h01 s).2
      _ = 1 := hs
theorem pr1m_relY {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (flip : Bool)
    (π : ∀ i, ↥((partGame w V0).V i) → ℝ) (hs : ∑ s, π 1 s = 1) :
    partY ((partGame w V0).expect (fun j => π j ∘ (pr1m_sig w V0 flip j).symm)) =
      if flip then 1 - ∑ s : ↥((partGame w V0).V 1), π 1 s * pr1m_ev s.1
      else ∑ s : ↥((partGame w V0).V 1), π 1 s * pr1m_ev s.1 := by
  rw [pr1m_expect1]
  have : ∑ s : ↥((partGame w V0).V 1),
      π 1 ((pr1m_sig w V0 flip 1).symm s) * pr1m_ev s.1 =
      ∑ s : ↥((partGame w V0).V 1), π 1 s * pr1m_ev (pr1m_sig w V0 flip 1 s).1 := by
    refine (Fintype.sum_equiv (pr1m_sig w V0 flip 1) _ _ (fun s => ?_)).symm
    simp
  show ∑ s : ↥((partGame w V0).V 1), π 1 ((pr1m_sig w V0 flip 1).symm s) * pr1m_ev s.1 = _
  rw [this]
  simp_rw [pr1m_sig1]
  cases flip
  · simp
  · simp only [if_true, mul_sub, mul_one, Finset.sum_sub_distrib, hs]
theorem pr1m_cont {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) :
    Continuous (fun π : ∀ i, ↥((partGame w V0).V i) → ℝ =>
      ∑ s : ↥((partGame w V0).V 1), π 1 s * pr1m_ev s.1) := by
  fun_prop
theorem pr1m_V0 {d : ℕ} (w : Fin d → ℤ) :
    ∃ V0 : Finset (Fin (d + 1) → ℝ), (V0 : Set _) = Set.extremePoints ℝ (partX w) := by
  have hfin := pr1m_ext_finite (fun r k => ((partInst w false).A r k : ℝ))
    (fun r => ((partInst w false).b r : ℝ))
  rw [← partInst_X w false]
  exact ⟨hfin.toFinset, Set.Finite.coe_toFinset hfin⟩
theorem pr1m_core {d : ℕ} (w : Fin d → ℤ) (flip : Bool) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (x : ∀ i, Fin ((partInst w flip).dims i) → ℝ)
    (hx : ((partInst w flip).game V0).IsProperEqPoint x) :
    (HasPartition w → (partInst w flip).p2 x = if flip then 0 else 1) ∧
    (¬ HasPartition w → (partInst w flip).p2 x = if flip then 1 else 0) := by
  obtain ⟨π, ⟨πt, εt, hpos, hε, hπt, heq⟩, hxe⟩ := hx
  have hp2 : (partInst w flip).p2 x =
      ∑ s : ↥((partGame w V0).V 1), π 1 s * pr1m_ev s.1 := by
    rw [← pr1m_p2 w V0 flip π]
    show x 1 _ = ((partInst w flip).game V0).expect π 1 _
    rw [hxe 1]
  rw [hp2]
  set a : ℕ → ℝ := fun t => ∑ s : ↥((partGame w V0).V 1), πt t 1 s * pr1m_ev s.1 with ha
  have hlim : Tendsto a atTop (𝓝 (∑ s : ↥((partGame w V0).V 1), π 1 s * pr1m_ev s.1)) :=
    ((pr1m_cont w V0).tendsto π).comp hπt
  have hmix : ∀ t, ∑ s, πt t 1 s = 1 := fun t => (heq t 1).1.2
  have hb : ∀ t, 0 ≤ a t ∧ a t ≤ 1 := fun t =>
    pr1m_bounds w V0 (πt t 1) (fun s => ((heq t 1).1.1 s).le) (hmix t)
  have hrel : ∀ t, partY ((partGame w V0).expect
      (fun j => πt t j ∘ (pr1m_sig w V0 flip j).symm)) = if flip then 1 - a t else a t :=
    fun t => pr1m_relY w V0 flip (πt t) (hmix t)
  have heps : ∀ t, (partGame w V0).toNF.IsEpsProperEq (εt t)
      (fun j => πt t j ∘ (pr1m_sig w V0 flip j).symm) := fun t =>
    pr1m_eps_relabel (((partInst w flip).game V0).toNF) ((partGame w V0).toNF)
      (pr1m_sig w V0 flip) (pr1m_hu w V0 flip) (εt t) (πt t) (heq t)
  constructor
  · intro hsol
    have hl : ∀ t, 1 - εt t ≤ (if flip then 1 - a t else a t) := fun t => by
      rw [← hrel t]; exact lemma_3_5 w V0 hV (εt t) (hpos t) _ (heps t) hsol
    cases flip
    · simp only [Bool.false_eq_true, if_false] at hl ⊢
      exact pr1m_lim1 a εt _ hlim hε (Filter.Eventually.of_forall hl) (fun t => (hb t).2)
    · simp only [if_true] at hl ⊢
      exact pr1m_lim0 a εt _ hlim hε (Filter.Eventually.of_forall fun t => by linarith [hl t])
        (fun t => (hb t).1)
  · intro hsol
    obtain ⟨ε₀, hε₀, h36⟩ := lemma_3_6 w V0 hV hsol
    have hev : ∀ᶠ t in atTop, (if flip then 1 - a t else a t) ≤ εt t := by
      filter_upwards [hε.eventually (Iio_mem_nhds hε₀)] with t ht
      rw [← hrel t]; exact h36 (εt t) (hpos t) (le_of_lt ht) _ (heps t)
    cases flip
    · simp only [Bool.false_eq_true, if_false] at hev ⊢
      exact pr1m_lim0 a εt _ hlim hε hev (fun t => (hb t).1)
    · simp only [if_true] at hev ⊢
      exact pr1m_lim1 a εt _ hlim hε (hev.mono fun t ht => by linarith) (fun t => (hb t).2)
theorem pr1m_spec {d : ℕ} (w : Fin d → ℤ) :
    (HasPartition w → (partInst w false).P2AlwaysPlays 1 ∧ (partInst w true).P2AlwaysPlays 0) ∧
    (¬ HasPartition w → (partInst w false).P2AlwaysPlays 0 ∧ (partInst w true).P2AlwaysPlays 1) := by
  obtain ⟨V0, hV⟩ := pr1m_V0 w
  have hV' : ∀ flip, (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partInst w flip).X :=
    fun flip => by rw [partInst_X]; exact hV
  refine ⟨fun hsol => ⟨⟨partInst_valid w false, V0, hV' false, fun x hx => ?_⟩,
    ⟨partInst_valid w true, V0, hV' true, fun x hx => ?_⟩⟩,
    fun hsol => ⟨⟨partInst_valid w false, V0, hV' false, fun x hx => ?_⟩,
    ⟨partInst_valid w true, V0, hV' true, fun x hx => ?_⟩⟩⟩
  · simpa using (pr1m_core w false V0 hV x hx).1 hsol
  · simpa using (pr1m_core w true V0 hV x hx).1 hsol
  · simpa using (pr1m_core w false V0 hV x hx).2 hsol
  · simpa using (pr1m_core w true V0 hV x hx).2 hsol
end ProperEqExtensive.PartRed
open ProperEqExtensive ProperEqExtensive.PartRed
theorem solution {d : ℕ} (w : Fin d → ℤ) :
    (HasPartition w → (partInst w false).P2AlwaysPlays 1 ∧ (partInst w true).P2AlwaysPlays 0) ∧
    (¬ HasPartition w → (partInst w false).P2AlwaysPlays 0 ∧ (partInst w true).P2AlwaysPlays 1) :=
  pr1m_spec w
