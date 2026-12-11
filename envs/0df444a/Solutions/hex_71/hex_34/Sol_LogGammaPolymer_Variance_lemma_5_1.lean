-- Prove2me | solution 1 for LogGammaPolymer.Variance.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:59:17.00881+00:00
-- url     : https://prove2.me/submissions/716f5049-1409-43f3-98ba-ed958e5df1b5

import Mathlib
import Definitions.hex_29.hex_68.Def_LogGammaPolymer_Variance_Paths
import Definitions.hex_cc.hex_0a.Def_LogGammaPolymer_Variance_Environment

open Finset LogGammaPolymer.Variance

private def countStep {L : ℕ} (d : Bool) (s : Fin L → Bool) (r : ℕ) : ℕ :=
  ∑ i : Fin L, if i.val < r ∧ s i = d then 1 else 0

private theorem count_true {L : ℕ} (s : Fin L → Bool) (r : ℕ) :
    countStep true s r = trueCount s r := by simp [countStep, trueCount]

private theorem count_false {L : ℕ} (s : Fin L → Bool) (r : ℕ) :
    countStep false s r = falseCount s r := by simp [countStep, falseCount]

private theorem count_total {L : ℕ} (s : Fin L → Bool) :
    countStep true s L + countStep false s L = L := by
  rw [countStep, countStep, ← sum_add_distrib]
  calc
    _ = ∑ _i : Fin L, (1 : ℕ) := by
      apply sum_congr rfl
      intro i _
      cases s i <;> simp [i.isLt]
    _ = L := by simp

private theorem count_cons {L : ℕ} (d e : Bool) (s : Fin L → Bool) (r : ℕ) :
    countStep d (Fin.cons e s) (r + 1) = (if e = d then 1 else 0) + countStep d s r := by
  unfold countStep
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_lt_succ, Fin.cons_zero, true_and, Fin.val_succ,
    Nat.add_lt_add_iff_right, Fin.cons_succ]

private theorem count_snoc {L : ℕ} (d e : Bool) (s : Fin L → Bool) (r : ℕ) :
    countStep d (Fin.snoc s e) r = countStep d s r + (if L < r ∧ e = d then 1 else 0) := by
  unfold countStep
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]

private def step (p : ℕ × ℕ) (d : Bool) : ℕ × ℕ :=
  (p.1 + (if d = true then 1 else 0), p.2 + (if d = false then 1 else 0))

private theorem pos_cons {L : ℕ} (p : ℕ × ℕ) (d : Bool) (s : Fin L → Bool) (r : ℕ) :
    upPos p (Fin.cons d s) (r + 1) = upPos (step p d) s r := by
  simp only [upPos, step, ← count_true, ← count_false, count_cons, Nat.add_assoc]

private theorem pos_snoc {L : ℕ} (p : ℕ × ℕ) (d : Bool) (s : Fin L → Bool)
    (r : ℕ) (hr : r ≤ L) : upPos p (Fin.snoc s d) r = upPos p s r := by
  simp [upPos, ← count_true, ← count_false, count_snoc, not_lt_of_ge hr]

private theorem pos_snoc_end {L : ℕ} (p : ℕ × ℕ) (d : Bool) (s : Fin L → Bool)
    (a : ℕ) (ha : countStep true (Fin.snoc s d) (L+1) = a) :
    upPos p (Fin.snoc s d) (L+1) = (p.1 + a, p.2 + (L+1-a)) := by
  have h := count_total (Fin.snoc s d)
  rw [ha] at h
  simp only [upPos, ← count_true, ← count_false, ha]
  congr 1
  omega

private theorem weight_snoc {L : ℕ} (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (d : Bool)
    (s : Fin L → Bool) :
    pathWeight Y p (Fin.snoc s d) = pathWeight Y p s * Y (upPos p (Fin.snoc s d) (L+1)) := by
  unfold pathWeight
  rw [prod_Icc_succ_top (by omega : 1 ≤ L + 1)]
  congr 1
  exact prod_congr rfl fun r hr => by rw [pos_snoc p d s r (mem_Icc.mp hr).2]

private theorem weight_range {L : ℕ} (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (s : Fin L → Bool) :
    pathWeight Y p s = ∏ r ∈ range L, Y (upPos p s (r + 1)) := by
  unfold pathWeight
  apply prod_bij (fun r _ => r - 1)
  · intro r hr
    simp only [mem_Icc] at hr
    exact mem_range.mpr (by omega)
  · intro r hr t ht he
    simp only [mem_Icc] at hr ht
    omega
  · intro r hr
    simp only [mem_range] at hr
    exact ⟨r+1, mem_Icc.mpr (by omega), by omega⟩
  · intro r hr
    simp only [mem_Icc] at hr
    rw [show r - 1 + 1 = r by omega]

private theorem weight_cons {L : ℕ} (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (d : Bool)
    (s : Fin L → Bool) : pathWeight Y p (Fin.cons d s) = Y (step p d) * pathWeight Y (step p d) s := by
  rw [weight_range, weight_range, prod_range_succ']
  simp only [pos_cons]
  simp [upPos, trueCount, falseCount, mul_comm]

private noncomputable def pathSum (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (L a : ℕ) : ℝ :=
  ∑ s : Fin L → Bool, if countStep true s L = a then pathWeight Y p s else 0

private theorem zgen_eq (Y : ℕ × ℕ → ℝ) (k l m n : ℕ) :
    Zgen Y k l m n = pathSum Y (k,l) ((m-k)+(n-l)) (m-k) := by
  classical
  unfold Zgen pathSum
  simp only [count_true, trueCount, Fin.isLt, true_and]
  rw [← sum_filter]
  exact (Finset.sum_subtype _ (fun s => by simp) _).symm

private theorem count_succ_top {L : ℕ} (d : Bool) (s : Fin L → Bool) :
    countStep d s (L+1) = countStep d s L := by
  unfold countStep
  exact sum_congr rfl fun i _ => by simp [i.isLt, i.isLt.trans (Nat.lt_succ_self L)]

private theorem split_last (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (L a : ℕ) :
    pathSum Y p (L+1) a =
      ((if 0 < a then pathSum Y p L (a-1) else 0) + pathSum Y p L a) *
        Y (p.1 + a, p.2 + (L+1-a)) := by
  classical
  unfold pathSum
  rw [← (Fin.snocEquiv (fun _ : Fin (L+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_mul]
  change (∑ s : Fin L → Bool, if countStep true (Fin.snoc s true) (L+1) = a then
    pathWeight Y p (Fin.snoc s true) else 0) +
    (∑ s : Fin L → Bool, if countStep true (Fin.snoc s false) (L+1) = a then
    pathWeight Y p (Fin.snoc s false) else 0) = _
  have splitTerm (d : Bool) (s : Fin L → Bool) :
      (if countStep true (Fin.snoc s d) (L+1) = a then pathWeight Y p (Fin.snoc s d) else 0) =
      (if countStep true s L + (if d = true then 1 else 0) = a then pathWeight Y p s else 0) *
        Y (p.1 + a, p.2 + (L+1-a)) := by
    have hc : countStep true (Fin.snoc s d) (L+1) =
        countStep true s L + (if d = true then 1 else 0) := by
      rw [count_snoc, count_succ_top]
      simp
    by_cases h : countStep true (Fin.snoc s d) (L+1) = a
    · simp only [h, hc.symm.trans h, if_true, weight_snoc, pos_snoc_end p d s a h]
    · have h' : countStep true s L + (if d = true then 1 else 0) ≠ a := fun he => h (hc.trans he)
      simp only [if_neg h, if_neg h', zero_mul]
  simp_rw [splitTerm]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ← sum_mul]
  congr 1
  split_ifs with ha
  · apply congrArg (· * Y (p.1 + a, p.2 + (L+1-a)))
    apply sum_congr rfl
    intro s _
    have h : countStep true s L + 1 = a ↔ countStep true s L = a-1 := by omega
    simp only [h]
  · apply congrArg (· * Y (p.1 + a, p.2 + (L+1-a)))
    exact sum_eq_zero fun s _ => if_neg (by omega)

private theorem pathSum_too_many (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (L a : ℕ) (h : L < a) :
    pathSum Y p L a = 0 := by
  unfold pathSum
  apply sum_eq_zero
  intro s _
  have ht := count_total s
  have : countStep true s L ≠ a := by omega
  simp [this]

private theorem exit_iff {L : ℕ} (s : Fin (L+1) → Bool) (d : Bool) :
    0 < Nat.findGreatest (fun k => ∀ i : Fin (L+1), i.val < k → s i = d) (L+1) ↔
      s 0 = d := by
  constructor
  · intro h
    have hs := Nat.findGreatest_spec (P := fun k => ∀ i : Fin (L+1), i.val < k → s i = d)
      (Nat.zero_le (L+1)) (by simp)
    exact hs 0 (by simpa using h)
  · intro h
    apply Nat.le_findGreatest (by omega : 1 ≤ L+1)
    intro i hi
    have : i = 0 := Fin.ext (by simpa using hi)
    simpa [this] using h

private theorem zr_first (Y : ℕ × ℕ → ℝ) (m n : ℕ) (d : Bool) :
    Zr Y m (n+1) (fun x => 0 < Nat.findGreatest
      (fun k => ∀ i : Fin (m + (n+1)), i.val < k → x.1 i = d) (m + (n+1))) =
    ∑ s : Fin (m+n+1) → Bool,
      if countStep true s (m+n+1) = m ∧ s 0 = d then pathWeight Y (0,0) s else 0 := by
  classical
  unfold Zr
  rw [sum_filter]
  trans (∑ x : Steps m (n+1), if x.1 0 = d then pathWeight Y (0,0) x.1 else 0)
  · apply sum_congr rfl
    intro x _
    have h := exit_iff x.1 d
    split_ifs <;> tauto
  have key :
      (∑ x : Steps m (n+1), if x.1 0 = d then pathWeight Y (0,0) x.1 else 0) =
      ∑ s ∈ univ.filter (fun s : Fin (m+n+1) → Bool => countStep true s (m+n+1) = m),
        if s 0 = d then pathWeight Y (0,0) s else 0 := by
    symm
    apply Finset.sum_subtype
    intro s
    simp only [mem_filter, mem_univ, true_and, count_true]
    change trueCount s (m+n+1) = m ↔ (univ.filter (fun i => s i = true)).card = m
    have filters : (univ.filter (fun i : Fin (m+n+1) => i.val < m+n+1 ∧ s i = true)) =
        (univ.filter (fun i => s i = true)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, i.isLt]
    unfold trueCount
    rw [filters]
  rw [key, sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases h : countStep true s (m+n+1) = m <;> simp [h]

private theorem split_first (Y : ℕ × ℕ → ℝ) (L a b : ℕ) (d : Bool)
    (ha : a = b + (if d = true then 1 else 0)) :
    (∑ s : Fin (L+1) → Bool,
      if countStep true s (L+1) = a ∧ s 0 = d then pathWeight Y (0,0) s else 0) =
    Y (step (0,0) d) * pathSum Y (step (0,0) d) L b := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (L+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  change (∑ s : Fin L → Bool, if countStep true (Fin.cons true s) (L+1) = a ∧
    @Fin.cons L (fun _ => Bool) true s 0 = d then pathWeight Y (0,0) (Fin.cons true s) else 0) +
    (∑ s : Fin L → Bool, if countStep true (Fin.cons false s) (L+1) = a ∧
    @Fin.cons L (fun _ => Bool) false s 0 = d then pathWeight Y (0,0) (Fin.cons false s) else 0) = _
  subst a
  cases d <;> simp only [Fin.cons_zero, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
    and_false, and_true, sum_const_zero, zero_add, add_zero, count_cons,
    weight_cons, pathSum, mul_sum]
  all_goals
    apply sum_congr rfl
    intro s _
    split_ifs <;> simp [*] <;> omega

private noncomputable def grid (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (i j : ℕ) : ℝ :=
  pathSum Y p (i+j) i

private theorem grid_zero (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : grid Y p 0 0 = 1 := by
  simp [grid, pathSum, countStep, pathWeight]

private theorem grid_east (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (i : ℕ) :
    grid Y p (i+1) 0 = grid Y p i 0 * Y (p.1+i+1, p.2) := by
  simp only [grid, split_last Y p i (i+1), Nat.zero_lt_succ, if_true,
    Nat.add_sub_cancel, pathSum_too_many Y p i (i+1) (Nat.lt_succ_self _), Nat.sub_self,
    add_zero, Nat.add_assoc]

private theorem grid_north (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (j : ℕ) :
    grid Y p 0 (j+1) = grid Y p 0 j * Y (p.1, p.2+j+1) := by
  simp [grid, split_last Y p j 0, Nat.add_assoc]

private theorem grid_rec (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (i j : ℕ) :
    grid Y p (i+1) (j+1) =
      (grid Y p i (j+1) + grid Y p (i+1) j) * Y (p.1+i+1, p.2+j+1) := by
  unfold grid
  rw [show i+1+(j+1) = (i+j+1)+1 by omega, split_last]
  rw [show i+j+1+1-(i+1)=j+1 by omega, show i+1+j=i+j+1 by omega]
  simp [Nat.add_assoc]

private theorem grid_pos (Y : ℕ × ℕ → ℝ) (hY : ∀ p : ℕ × ℕ, p ≠ (0,0) → 0 < Y p)
    (p : ℕ × ℕ) (i j : ℕ) : 0 < grid Y p i j := by
  match i, j with
  | 0, 0 => rw [grid_zero]; norm_num
  | i+1, 0 => rw [grid_east]; exact mul_pos (grid_pos Y hY p i 0) (hY _ (by simp))
  | 0, j+1 => rw [grid_north]; exact mul_pos (grid_pos Y hY p 0 j) (hY _ (by simp))
  | i+1, j+1 =>
      rw [grid_rec]
      exact mul_pos (add_pos (grid_pos Y hY p i (j+1)) (grid_pos Y hY p (i+1) j))
        (hY _ (by simp))
termination_by i+j

-- The two determinants compare horizontal and vertical ratios, respectively.
private theorem compare_grid (F G W : ℕ → ℕ → ℝ)
    (hw : ∀ i j, 0 ≤ W i j)
    (hf : ∀ i j, F (i+1) (j+1) = (F i (j+1) + F (i+1) j) * W i j)
    (hg : ∀ i j, G (i+1) (j+1) = (G i (j+1) + G (i+1) j) * W i j)
    (hbottom : ∀ i, F i 0 * G (i+1) 0 ≤ F (i+1) 0 * G i 0)
    (hleft : ∀ j, F 0 (j+1) * G 0 j ≤ F 0 j * G 0 (j+1))
    (hG : ∀ i j, 0 < G i j) :
    ∀ i j, (F i j * G (i+1) j ≤ F (i+1) j * G i j) ∧
      (F i (j+1) * G i j ≤ F i j * G i (j+1)) := by
  let R := fun i j => F i j / G i j
  have bottom (i : ℕ) : R i 0 ≤ R (i+1) 0 := (div_le_div_iff₀ (hG _ _) (hG _ _)).mpr (hbottom i)
  have left (j : ℕ) : R 0 (j+1) ≤ R 0 j := (div_le_div_iff₀ (hG _ _) (hG _ _)).mpr (hleft j)
  have inside (i j : ℕ) (h : R i (j+1) ≤ R (i+1) j) :
      R i (j+1) ≤ R (i+1) (j+1) ∧ R (i+1) (j+1) ≤ R (i+1) j := by
    have hh := (div_le_div_iff₀ (hG _ _) (hG _ _)).mp h
    have hm := mul_le_mul_of_nonneg_right hh (hw i j)
    constructor
    · apply (div_le_div_iff₀ (hG _ _) (hG _ _)).mpr
      rw [hf, hg]
      linarith only [hm]
    · apply (div_le_div_iff₀ (hG _ _) (hG _ _)).mpr
      rw [hf, hg]
      linarith only [hm]
  have monotone (i j : ℕ) : R i j ≤ R (i+1) j ∧ R i (j+1) ≤ R i j := by
    induction i generalizing j with
    | zero =>
      induction j with
      | zero => exact ⟨bottom 0, left 0⟩
      | succ j ih => exact ⟨(inside 0 j (ih.2.trans ih.1)).1, left (j+1)⟩
    | succ i ih =>
      induction j with
      | zero => exact ⟨bottom (i+1), (inside i 0 ((ih 0).2.trans (ih 0).1)).2⟩
      | succ j hj =>
          exact ⟨(inside (i+1) j (hj.2.trans hj.1)).1,
            (inside i (j+1) ((ih (j+1)).2.trans (ih (j+1)).1)).2⟩
  intro i j
  exact ⟨(div_le_div_iff₀ (hG _ _) (hG _ _)).mp (monotone i j).1,
    (div_le_div_iff₀ (hG _ _) (hG _ _)).mp (monotone i j).2⟩

private theorem compare_polymer (Y : ℕ × ℕ → ℝ)
    (hY : ∀ p : ℕ × ℕ, p ≠ (0,0) → 0 < Y p) (i j : ℕ) :
    grid Y (0,1) (i+2) j / grid Y (0,1) (i+1) j ≤
        grid Y (1,1) (i+1) j / grid Y (1,1) i j ∧
      grid Y (1,1) (i+1) j / grid Y (1,1) i j ≤
        grid Y (1,0) (i+1) (j+1) / grid Y (1,0) i (j+1) := by
  let A := fun i j => grid Y (0,1) (i+1) j
  let B := grid Y (1,1)
  let C := fun i j => grid Y (1,0) i (j+1)
  let W := fun i j : ℕ => Y (i+2,j+2)
  have hW (i j : ℕ) : 0 < W i j := hY _ (by simp)
  have hA (i j : ℕ) : 0 < A i j := grid_pos Y hY _ _ _
  have hB (i j : ℕ) : 0 < B i j := grid_pos Y hY _ _ _
  have hC (i j : ℕ) : 0 < C i j := grid_pos Y hY _ _ _
  have ar (i j : ℕ) : A (i+1) (j+1) = (A i (j+1) + A (i+1) j) * W i j := by
    simpa [A, W, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using grid_rec Y (0,1) (i+1) j
  have br (i j : ℕ) : B (i+1) (j+1) = (B i (j+1) + B (i+1) j) * W i j := by
    simpa [B, W, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using grid_rec Y (1,1) i j
  have cr (i j : ℕ) : C (i+1) (j+1) = (C i (j+1) + C (i+1) j) * W i j := by
    simpa [C, W, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using grid_rec Y (1,0) i (j+1)
  have ae (i : ℕ) : A (i+1) 0 = A i 0 * Y (i+2,1) := by
    simpa [A] using grid_east Y (0,1) (i+1)
  have be (i : ℕ) : B (i+1) 0 = B i 0 * Y (i+2,1) := by
    simpa [B, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using grid_east Y (1,1) i
  have ce (i : ℕ) : C (i+1) 0 = (C i 0 + grid Y (1,0) (i+1) 0) * Y (i+2,1) := by
    simpa [C, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using grid_rec Y (1,0) i 0
  have an (j : ℕ) : A 0 (j+1) = (grid Y (0,1) 0 (j+1) + A 0 j) * Y (1,j+2) := by
    simpa [A, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using grid_rec Y (0,1) 0 j
  have bn (j : ℕ) : B 0 (j+1) = B 0 j * Y (1,j+2) := by
    simpa [B, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using grid_north Y (1,1) j
  have cn (j : ℕ) : C 0 (j+1) = C 0 j * Y (1,j+2) := by
    simpa [C] using grid_north Y (1,0) (j+1)
  have bottomBA (i : ℕ) : B i 0 * A (i+1) 0 ≤ B (i+1) 0 * A i 0 := by
    rw [ae, be]
    ring_nf
    rfl
  have leftBA (j : ℕ) : B 0 (j+1) * A 0 j ≤ B 0 j * A 0 (j+1) := by
    rw [an, bn]
    have hp := mul_nonneg (mul_nonneg (hB 0 j).le (grid_pos Y hY (0,1) 0 (j+1)).le)
      (hY (1,j+2) (by simp)).le
    linarith only [hp]
  have bottomCB (i : ℕ) : C i 0 * B (i+1) 0 ≤ C (i+1) 0 * B i 0 := by
    rw [ce, be]
    have hp := mul_nonneg (mul_nonneg (hB i 0).le (grid_pos Y hY (1,0) (i+1) 0).le)
      (hY (i+2,1) (by simp)).le
    linarith only [hp]
  have leftCB (j : ℕ) : C 0 (j+1) * B 0 j ≤ C 0 j * B 0 (j+1) := by
    rw [cn, bn]
    ring_nf
    rfl
  have hBA := (compare_grid B A W (fun i j => (hW i j).le) br ar bottomBA leftBA hA i j).1
  have hCB := (compare_grid C B W (fun i j => (hW i j).le) cr br bottomCB leftCB hB i j).1
  change A (i+1) j / A i j ≤ B (i+1) j / B i j ∧
    B (i+1) j / B i j ≤ C (i+1) j / C i j
  exact ⟨(div_le_div_iff₀ (hA i j) (hB i j)).mpr (by simpa [mul_comm] using hBA),
    (div_le_div_iff₀ (hB i j) (hC i j)).mpr (by simpa [mul_comm] using hCB)⟩

private theorem zr_north (Y : ℕ × ℕ → ℝ) (m j : ℕ) :
    Zr Y m (j+1) (fun x => 0 < ξy x.1) = Y (0,1) * grid Y (0,1) m j := by
  unfold ξy
  rw [zr_first, split_first Y (m+j) m m false (by simp)]
  rfl

private theorem zr_east (Y : ℕ × ℕ → ℝ) (i j : ℕ) :
    Zr Y (i+1) (j+1) (fun x => 0 < ξx x.1) = Y (1,0) * grid Y (1,0) i (j+1) := by
  unfold ξx
  rw [zr_first, split_first Y (i+1+j) (i+1) i true (by simp)]
  rw [show i+1+j = i+(j+1) by omega]
  rfl

theorem solution (Y : ℕ × ℕ → ℝ) (hY : ∀ p : ℕ × ℕ, p ≠ (0, 0) → 0 < Y p)
    (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    Zr Y m n (fun x => 0 < ξy x.1) / Zr Y (m - 1) n (fun x => 0 < ξy x.1) ≤
        Zgen Y 1 1 m n / Zgen Y 1 1 (m - 1) n ∧
      Zgen Y 1 1 m n / Zgen Y 1 1 (m - 1) n ≤
        Zr Y m n (fun x => 0 < ξx x.1) / Zr Y (m - 1) n (fun x => 0 < ξx x.1) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i+2 := ⟨m-2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  rw [show i+2-1=i+1 by omega]
  rw [zr_north, zr_north, zr_east, zr_east, zgen_eq, zgen_eq]
  rw [show i+2-1=i+1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [mul_div_mul_left _ _ (ne_of_gt (hY (0,1) (by simp))),
    mul_div_mul_left _ _ (ne_of_gt (hY (1,0) (by simp)))]
  exact compare_polymer Y hY i j
