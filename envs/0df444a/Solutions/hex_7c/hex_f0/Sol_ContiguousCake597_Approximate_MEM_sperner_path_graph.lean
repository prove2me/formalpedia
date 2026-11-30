-- Prove2me | solution 1 for ContiguousCake597.Approximate.MEM.sperner_path_graph
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:25:38.624078+00:00
-- url     : https://prove2.me/submissions/fa22015f-24ee-4979-ab04-8653b7ddd257

import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs



namespace ContiguousCake597.Approximate.MEM
open Equiv

theorem ma_cr_val {d : ℕ} (c q : Fin d) :
    (Fin.cycleRange c q).val = if q.val < c.val then q.val + 1 else if q.val = c.val then 0 else q.val := by
  rcases lt_trichotomy q c with h | h | h
  · rw [Fin.coe_cycleRange_of_lt h]; have := Fin.lt_def.mp h; rw [if_pos this]
  · subst h; rw [Fin.coe_cycleRange_of_le le_rfl]; simp
  · rw [Fin.cycleRange_of_gt h]; have := Fin.lt_def.mp h
    rw [if_neg (by omega), if_neg (by omega)]

theorem ma_crs_val {d : ℕ} (c p : Fin d) :
    ((Fin.cycleRange c).symm p).val = if p.val = 0 then c.val else if p.val ≤ c.val then p.val - 1 else p.val := by
  have key : ∀ q : Fin d, Fin.cycleRange c q = p → ((Fin.cycleRange c).symm p) = q := by
    intro q hq; rw [← hq]; simp
  by_cases h0 : p.val = 0
  · rw [key c (Fin.ext (by rw [ma_cr_val]; split_ifs <;> simp_all <;> omega))]; simp [h0]
  · by_cases h1 : p.val ≤ c.val
    · rw [key ⟨p.val - 1, by omega⟩ (Fin.ext (by rw [ma_cr_val]; split_ifs <;> simp_all <;> omega))]; simp [h0, h1]
    · rw [key p (Fin.ext (by rw [ma_cr_val]; split_ifs <;> simp_all <;> omega))]; simp [h0, h1]

variable {d : ℕ}

theorem ma_vert (R : Room d) (j : ℕ) (i : Fin d) :
    R.vert j i = R.x i + if (R.π.symm i).val < j then 1 else 0 := rfl

/-- In a room fixing coordinates ≥ k, π maps coordinates < k to < k. -/
theorem ma_pi_lt {R : Room d} (hfix : ∀ i : Fin d, R.k ≤ i.val → R.π i = i) (i : Fin d) :
    i.val < R.k ↔ (R.π i).val < R.k := by
  constructor
  · intro h; by_contra h'; push Not at h'
    have h2 := hfix _ h'
    have h3 := R.π.injective h2; rw [h3] at h'; omega
  · intro h; by_contra h'; push Not at h'; rw [hfix i h'] at h; omega

theorem ma_pisymm_lt {R : Room d} (hfix : ∀ i : Fin d, R.k ≤ i.val → R.π i = i) (i : Fin d) :
    i.val < R.k ↔ (R.π.symm i).val < R.k := by
  rw [ma_pi_lt hfix (R.π.symm i)]; simp

theorem ma_pisymm_fix {R : Room d} (hfix : ∀ i : Fin d, R.k ≤ i.val → R.π i = i) (i : Fin d)
    (h : R.k ≤ i.val) : R.π.symm i = i := by
  rw [Equiv.symm_apply_eq]; exact (hfix i h).symm

/-! ### the three pivots -/

theorem ma_nbr0 (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) :
    R.nbr 0 = { k := R.k
                x := Function.update R.x (R.π ⟨0, by omega⟩) (R.x (R.π ⟨0, by omega⟩) + 1)
                π := R.π * Fin.cycleRange ⟨R.k - 1, by omega⟩ } := by
  unfold Room.nbr; rw [dif_pos h, if_pos rfl]

theorem ma_nbrk (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) :
    R.nbr R.k = (⟨R.k,
        Function.update R.x (R.π ⟨R.k - 1, by omega⟩) (R.x (R.π ⟨R.k - 1, by omega⟩) - 1),
        R.π * (Fin.cycleRange ⟨R.k - 1, by omega⟩)⁻¹⟩ : Room d) := by
  unfold Room.nbr; rw [dif_pos h, if_neg (by omega), if_pos rfl]

theorem ma_nbrm (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (j : ℕ) (hj0 : 1 ≤ j) (hj : j < R.k) :
    R.nbr j = (⟨R.k, R.x, R.π * Equiv.swap ⟨j - 1, by omega⟩ ⟨j, by omega⟩⟩ : Room d) := by
  unfold Room.nbr; rw [dif_pos h, if_neg (by omega), if_neg (by omega), dif_pos hj]

theorem ma_up (M : ℕ) (R : Room d) (h : R.k < d) :
    R.up M = (⟨R.k + 1, Function.update R.x ⟨R.k, h⟩ (M - 1),
               R.π * (Fin.cycleRange ⟨R.k, h⟩)⁻¹⟩ : Room d) := by
  unfold Room.up; rw [dif_pos h]

end ContiguousCake597.Approximate.MEM

namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

theorem ma_symm_mul (π σ : Perm (Fin d)) (i : Fin d) : (π * σ).symm i = σ.symm (π.symm i) := rfl

theorem ma_pisymm_eq_iff (π : Perm (Fin d)) (i a : Fin d) : π.symm i = a ↔ i = π a := by
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [h]; simp

/-- (V0) -/
theorem ma_vert_nbr0 (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (t : ℕ) (ht : t + 1 ≤ R.k) :
    (R.nbr 0).vert t = R.vert (t+1) := by
  funext i
  rw [ma_nbr0 R h]
  simp only [Room.vert, ma_symm_mul, ma_crs_val]
  by_cases hi : i = R.π ⟨0, by omega⟩
  · subst hi; simp
    omega
  · have hp : (R.π.symm i).val ≠ 0 := by
      intro h0; apply hi; rw [← ma_pisymm_eq_iff]; exact Fin.ext h0
    rw [Function.update_of_ne hi]
    simp only [hp, if_false]
    split_ifs <;> omega

theorem ma_vert_nbr0_last (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) :
    (R.nbr 0).vert R.k = Function.update (R.vert R.k) (R.π ⟨0, by omega⟩)
      (R.vert R.k (R.π ⟨0, by omega⟩) + 1) := by
  funext i
  rw [ma_nbr0 R h]
  simp only [Room.vert, ma_symm_mul, ma_crs_val]
  by_cases hi : i = R.π ⟨0, by omega⟩
  · subst hi; simp; split_ifs <;> omega
  · have hp : (R.π.symm i).val ≠ 0 := by
      intro h0; apply hi; rw [← ma_pisymm_eq_iff]; exact Fin.ext h0
    rw [Function.update_of_ne hi, Function.update_of_ne hi]
    simp only [Room.vert, hp, if_false]
    split_ifs <;> omega

/-- (Vk) -/
theorem ma_vert_nbrk (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (t : ℕ) (ht : t + 1 ≤ R.k)
    (hx : 1 ≤ R.x (R.π ⟨R.k - 1, by omega⟩)) :
    (R.nbr R.k).vert (t+1) = R.vert t := by
  funext i
  rw [ma_nbrk R h]
  simp only [Room.vert, ma_symm_mul, Perm.inv_def, symm_symm, ma_cr_val]
  by_cases hi : i = R.π ⟨R.k - 1, by omega⟩
  · subst hi; simp; split_ifs <;> omega
  · have hp : (R.π.symm i).val ≠ R.k - 1 := by
      intro h0; apply hi; rw [← ma_pisymm_eq_iff]; exact Fin.ext h0
    rw [Function.update_of_ne hi]
    simp only [Fin.val_mk, hp, if_false]
    split_ifs <;> omega

theorem ma_vert_nbrk_zero (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) :
    (R.nbr R.k).vert 0 = Function.update (R.vert 0) (R.π ⟨R.k - 1, by omega⟩)
      (R.vert 0 (R.π ⟨R.k - 1, by omega⟩) - 1) := by
  funext i
  rw [ma_nbrk R h]
  simp only [Room.vert, Nat.not_lt_zero, if_false, add_zero]
  by_cases hi : i = R.π ⟨R.k - 1, by omega⟩
  · subst hi; simp
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]; simp [Room.vert]

/-- (Vm) -/
theorem ma_vert_nbrm (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (j : ℕ) (hj0 : 1 ≤ j) (hj : j < R.k)
    (t : ℕ) (ht : t ≠ j) : (R.nbr j).vert t = R.vert t := by
  funext i
  rw [ma_nbrm R h j hj0 hj]
  simp only [Room.vert, ma_symm_mul, symm_swap]
  congr 1
  simp only [swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [Fin.ext_iff] <;> omega

theorem ma_vert_nbrm_j (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (j : ℕ) (hj0 : 1 ≤ j) (hj : j < R.k) :
    (R.nbr j).vert j = Function.update (R.vert (j-1)) (R.π ⟨j, by omega⟩)
      (R.vert (j-1) (R.π ⟨j, by omega⟩) + 1) := by
  funext i
  rw [ma_nbrm R h j hj0 hj]
  simp only [Room.vert, ma_symm_mul, symm_swap]
  by_cases hi : i = R.π ⟨j, by omega⟩
  · subst hi; simp; split_ifs <;> omega
  · rw [Function.update_of_ne hi]
    have hp : R.π.symm i ≠ ⟨j, by omega⟩ := by
      intro h0; apply hi; rw [← ma_pisymm_eq_iff]; exact h0
    congr 1
    simp only [swap_apply_def]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [Fin.ext_iff] <;> omega

/-- (Vu) -/
theorem ma_vert_up (M : ℕ) (R : Room d) (hk : R.k < d) (hfix : R.π ⟨R.k, hk⟩ = ⟨R.k, hk⟩)
    (hxM : R.x ⟨R.k, hk⟩ = M) (hM : 1 ≤ M) (t : ℕ) (ht : t ≤ R.k) :
    (R.up M).vert (t+1) = R.vert t := by
  funext i
  rw [ma_up M R hk]
  simp only [Room.vert, ma_symm_mul, Perm.inv_def, symm_symm, ma_cr_val]
  have hs : R.π.symm ⟨R.k, hk⟩ = ⟨R.k, hk⟩ := by rw [ma_pisymm_eq_iff]; exact hfix.symm
  by_cases hi : i = ⟨R.k, hk⟩
  · subst hi; rw [hs]; simp; split_ifs <;> omega
  · have hp : (R.π.symm i).val ≠ R.k := by
      intro h0; apply hi
      have h1 : R.π.symm i = ⟨R.k, hk⟩ := Fin.ext h0
      rw [ma_pisymm_eq_iff] at h1; rw [h1, hfix]
    rw [Function.update_of_ne hi]
    simp only [Fin.val_mk, hp, if_false]
    split_ifs <;> omega

theorem ma_vert_up_zero (M : ℕ) (R : Room d) (hk : R.k < d) :
    (R.up M).vert 0 = Function.update R.x ⟨R.k, hk⟩ (M - 1) := by
  funext i
  rw [ma_up M R hk]
  simp [Room.vert]

end ContiguousCake597.Approximate.MEM


namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

theorem ma_room_ext {R R' : Room d} (hk : R.k = R'.k) (hx : R.x = R'.x) (hπ : R.π = R'.π) :
    R = R' := by
  cases R; cases R'; simp_all

theorem ma_cr_self {d : ℕ} (c : Fin d) : Fin.cycleRange c c = ⟨0, Nat.zero_lt_of_lt c.isLt⟩ :=
  Fin.ext (by rw [ma_cr_val]; simp)

theorem ma_crs_zero {d : ℕ} (c : Fin d) (h0 : 0 < d) : (Fin.cycleRange c).symm ⟨0, h0⟩ = c :=
  Fin.ext (by rw [ma_crs_val]; simp)

theorem ma_nbr0_mk (K : ℕ) (x : Fin d → ℕ) (π : Perm (Fin d)) (h : 1 ≤ K ∧ K ≤ d) :
    (⟨K, x, π⟩ : Room d).nbr 0 = ⟨K, Function.update x (π ⟨0, by omega⟩) (x (π ⟨0, by omega⟩) + 1),
      π * Fin.cycleRange ⟨K - 1, by omega⟩⟩ := ma_nbr0 _ h

theorem ma_nbrk_mk (K : ℕ) (x : Fin d → ℕ) (π : Perm (Fin d)) (h : 1 ≤ K ∧ K ≤ d) :
    (⟨K, x, π⟩ : Room d).nbr K = ⟨K, Function.update x (π ⟨K - 1, by omega⟩) (x (π ⟨K - 1, by omega⟩) - 1),
      π * (Fin.cycleRange ⟨K - 1, by omega⟩)⁻¹⟩ := ma_nbrk ⟨K, x, π⟩ h

theorem ma_nbrm_mk (K : ℕ) (x : Fin d → ℕ) (π : Perm (Fin d)) (h : 1 ≤ K ∧ K ≤ d) (j : ℕ)
    (hj0 : 1 ≤ j) (hj : j < K) :
    (⟨K, x, π⟩ : Room d).nbr j = ⟨K, x, π * Equiv.swap ⟨j - 1, by omega⟩ ⟨j, by omega⟩⟩ :=
  ma_nbrm ⟨K, x, π⟩ h j hj0 hj

theorem ma_up_mk (M K : ℕ) (x : Fin d → ℕ) (π : Perm (Fin d)) (h : K < d) :
    (⟨K, x, π⟩ : Room d).up M = ⟨K + 1, Function.update x ⟨K, h⟩ (M - 1),
      π * (Fin.cycleRange ⟨K, h⟩)⁻¹⟩ := ma_up M ⟨K, x, π⟩ h

/-- (I0) -/
theorem ma_nbr0_nbrk (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) : (R.nbr 0).nbr R.k = R := by
  rw [ma_nbr0 R h, ma_nbrk_mk _ _ _ h]
  apply ma_room_ext
  · rfl
  · simp only []
    rw [Perm.mul_apply, ma_cr_self]; simp
  · simp [mul_assoc]

/-- (Ik) -/
theorem ma_nbrk_nbr0 (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d)
    (hx1 : 1 ≤ R.x (R.π ⟨R.k - 1, by omega⟩)) : (R.nbr R.k).nbr 0 = R := by
  rw [ma_nbrk R h, ma_nbr0_mk _ _ _ h]
  apply ma_room_ext
  · rfl
  · simp only []
    rw [Perm.mul_apply, Perm.inv_def, ma_crs_zero]; simp; omega
  · simp [mul_assoc]

/-- (Im) -/
theorem ma_nbrm_nbrm (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (j : ℕ) (hj0 : 1 ≤ j) (hj : j < R.k) :
    (R.nbr j).nbr j = R := by
  rw [ma_nbrm R h j hj0 hj, ma_nbrm_mk _ _ _ h j hj0 hj]
  apply ma_room_ext
  · rfl
  · rfl
  · simp [mul_assoc]

/-- The level-(k-1) room reached through the down-door. -/
def ma_down (R : Room d) : Room d := ⟨R.k - 1, (R.nbr 0).x, (R.nbr 0).π⟩

theorem ma_down_eq (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) :
    ma_down R = ⟨R.k - 1, Function.update R.x (R.π ⟨0, by omega⟩) (R.x (R.π ⟨0, by omega⟩) + 1),
      R.π * Fin.cycleRange ⟨R.k - 1, by omega⟩⟩ := by
  simp only [ma_down]; rw [ma_nbr0 R h]

/-- up ∘ down = id at a down-door configuration. -/
theorem ma_up_down (M : ℕ) (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d)
    (hπ0 : R.π ⟨0, by omega⟩ = ⟨R.k - 1, by omega⟩)
    (hxk : R.x ⟨R.k - 1, by omega⟩ + 1 = M) : (ma_down R).up M = R := by
  rw [ma_down_eq R h, ma_up_mk _ _ _ _ (by omega)]
  apply ma_room_ext
  · simp only []; omega
  · simp only []; rw [hπ0]
    funext i
    by_cases hi : i = ⟨R.k - 1, by omega⟩
    · subst hi; simp; omega
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  · simp [mul_assoc]

/-- down ∘ up = id. -/
theorem ma_down_up (M : ℕ) (R : Room d) (hk : R.k < d) (hfix : R.π ⟨R.k, hk⟩ = ⟨R.k, hk⟩)
    (hxM : R.x ⟨R.k, hk⟩ = M) (hM : 1 ≤ M) : ma_down (R.up M) = R := by
  rw [ma_up M R hk]
  have h' : 1 ≤ R.k + 1 ∧ R.k + 1 ≤ d := by omega
  rw [ma_down_eq _ h']
  simp only []
  have hc : (⟨R.k + 1 - 1, by omega⟩ : Fin d) = ⟨R.k, hk⟩ := Fin.ext (by simp)
  have ha : (R.π * (Fin.cycleRange ⟨R.k, hk⟩)⁻¹) ⟨0, by omega⟩ = ⟨R.k, hk⟩ := by
    rw [Perm.mul_apply, Perm.inv_def, ma_crs_zero, hfix]
  apply ma_room_ext
  · simp only []; omega
  · simp only []; rw [ha]; funext i
    by_cases hi : i = ⟨R.k, hk⟩
    · subst hi; simp; omega
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  · simp only []; rw [hc]; simp [mul_assoc]

end ContiguousCake597.Approximate.MEM


namespace ContiguousCake597.Approximate.MEM
open Equiv

def ma_invR : List ℕ → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => decide (b < a)) + ma_invR l

theorem ma_countP_range_getD (l : List ℕ) (p : ℕ → Bool) :
    (List.range l.length).countP (fun b => p (l.getD b 0)) = l.countP p := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map, List.countP_cons]
    simp only [Function.comp_def, Nat.succ_eq_add_one, List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]

def ma_G (l : List ℕ) (a : ℕ) : ℕ :=
  (List.range l.length).countP (fun b => decide (a < b ∧ l.getD b 0 < l.getD a 0))

theorem ma_inv_eq_sum (l : List ℕ) : inv l = ((List.range l.length).map (ma_G l)).sum := by
  unfold inv; rw [List.countP_flatMap]
  congr 1; apply List.map_congr_left; intro a _
  simp [ma_G, List.countP_map, Function.comp_def]

theorem ma_G_zero (x : ℕ) (l : List ℕ) : ma_G (x :: l) 0 = l.countP (fun b => decide (b < x)) := by
  unfold ma_G
  rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
  simp only [Function.comp_def, Nat.succ_eq_add_one, List.getD_cons_succ, List.getD_cons_zero]
  simp only [Nat.lt_irrefl, false_and, decide_false, Bool.false_eq_true, if_false, add_zero,
    Nat.zero_lt_succ, true_and]
  exact ma_countP_range_getD l (fun b => decide (b < x))

theorem ma_G_succ (x : ℕ) (l : List ℕ) (a : ℕ) : ma_G (x :: l) (a+1) = ma_G l a := by
  unfold ma_G
  rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
  simp only [Function.comp_def, Nat.succ_eq_add_one, List.getD_cons_succ]
  simp

theorem ma_inv_cons (x : ℕ) (l : List ℕ) :
    inv (x :: l) = l.countP (fun b => decide (b < x)) + inv l := by
  rw [ma_inv_eq_sum, ma_inv_eq_sum, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.sum_cons, ma_G_zero, List.map_map]
  congr 2
  apply List.map_congr_left; intro a _
  simp [ma_G_succ]

theorem ma_inv_eq_invR (l : List ℕ) : inv l = ma_invR l := by
  induction l with
  | nil => simp [inv, ma_invR]
  | cons x l ih => rw [ma_inv_cons, ih, ma_invR]

def ma_cross (X Y : List ℕ) : ℕ := (X.map fun x => Y.countP (fun b => decide (b < x))).sum

theorem ma_invR_append (X Y : List ℕ) :
    ma_invR (X ++ Y) = ma_invR X + ma_invR Y + ma_cross X Y := by
  induction X with
  | nil => simp [ma_invR, ma_cross]
  | cons x X ih =>
    simp only [List.cons_append, ma_invR, ih, ma_cross, List.map_cons, List.sum_cons, List.countP_append]
    omega

theorem ma_cross_perm (X : List ℕ) {Y Y' : List ℕ} (h : Y.Perm Y') : ma_cross X Y = ma_cross X Y' := by
  unfold ma_cross; congr 1; apply List.map_congr_left; intro x _; exact h.countP_eq _

theorem ma_cross_cons (m : List ℕ) (a : ℕ) (B : List ℕ) :
    ma_cross m (a :: B) = ma_cross m B + m.countP (fun x => decide (a < x)) := by
  induction m with
  | nil => simp [ma_cross]
  | cons x m ih =>
    simp only [ma_cross] at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.countP_cons (l := B),
      List.countP_cons (l := m)]
    split_ifs <;> simp_all <;> omega

theorem ma_countP_lt_gt (m : List ℕ) (a : ℕ) (h : a ∉ m) :
    m.countP (fun b => decide (b < a)) + m.countP (fun x => decide (a < x)) = m.length := by
  induction m with
  | nil => simp
  | cons x m ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.countP_cons, List.length_cons, ih h.2]
    have : x ≠ a := fun e => h.1 e.symm
    split_ifs <;> simp_all <;> omega

theorem ma_invR_cons (a : ℕ) (l : List ℕ) :
    ma_invR (a :: l) = l.countP (fun b => decide (b < a)) + ma_invR l := rfl

/-- Moving `a` across `m` changes the inversion count by `|m|` mod 2. -/
theorem ma_invR_move (A m B : List ℕ) (a : ℕ) (h : a ∉ m) :
    (ma_invR (A ++ a :: (m ++ B)) + ma_invR (A ++ (m ++ a :: B))) % 2 = m.length % 2 := by
  rw [ma_invR_append A, ma_invR_append A, ma_cross_perm A (List.perm_middle).symm,
    ma_invR_cons, ma_invR_append m B, ma_invR_append m (a :: B), ma_invR_cons, ma_cross_cons,
    List.countP_append]
  have := ma_countP_lt_gt m a h
  omega

theorem ma_invR_append_max (X : List ℕ) (k : ℕ) (h : ∀ x ∈ X, x ≤ k) :
    ma_invR (X ++ [k]) = ma_invR X := by
  rw [ma_invR_append]
  have : ma_cross X [k] = 0 := by
    unfold ma_cross
    rw [List.sum_eq_zero]
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := h x hx
    simp; omega
  simp [this, ma_invR]

end ContiguousCake597.Approximate.MEM


namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

theorem ma_range_split (k j : ℕ) (hj : j ≤ k) :
    List.range (k+1) = List.range j ++ j :: List.range' (j+1) (k-j) := by
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ]
  rw [show (k + 1) = j + (k - j + 1) by omega, ← List.range'_append]
  simp

theorem ma_filter_ne_range (k j : ℕ) (hj : j ≤ k) :
    (List.range (k+1)).filter (fun t => decide (t ≠ j)) = List.range j ++ List.range' (j+1) (k-j) := by
  rw [ma_range_split k j hj, List.filter_append, List.filter_cons]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
  congr 1
  · rw [List.filter_eq_self]; intro a ha; simp at ha; simp; omega
  · rw [List.filter_eq_self]; intro a ha; simp at ha; simp; omega

theorem ma_facet_eq (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j : ℕ) (hj : j ≤ R.k) :
    R.facetLabels lab j = (List.range j).map (fun t => lab (R.vert t)) ++
      (List.range' (j+1) (R.k-j)).map (fun t => lab (R.vert t)) := by
  unfold Room.facetLabels; rw [ma_filter_ne_range _ _ hj, List.map_append]

/-! ### rotation of a segment -/

def ma_rot (L : List ℕ) (i j : ℕ) (h : i < L.length) : List ℕ :=
  L.take i ++ ((L.drop (i+1)).take (j - i) ++ L[i] :: L.drop (j+1))

theorem ma_rot_parity (L : List ℕ) (i j : ℕ) (h : i < L.length) (hij : i ≤ j) (hj : j < L.length)
    (hL : L.Nodup) : (ma_invR L + ma_invR (ma_rot L i j h)) % 2 = (j - i) % 2 := by
  have e : L = L.take i ++ L[i] :: ((L.drop (i+1)).take (j - i) ++ L.drop (j+1)) := by
    conv_lhs => rw [← List.take_append_drop i L]
    congr 1
    rw [List.drop_eq_getElem_cons h]
    congr 1
    conv_lhs => rw [← List.take_append_drop (j - i) (L.drop (i+1))]
    rw [List.drop_drop]; congr 2; omega
  have hm : ((L.drop (i+1)).take (j - i)).length = j - i := by
    simp; omega
  have hn : L[i] ∉ (L.drop (i+1)).take (j - i) := by
    intro hmem
    have hL' := hL
    rw [e] at hL'
    rw [List.nodup_append] at hL'
    have := hL'.2.1
    rw [List.nodup_cons] at this
    exact this.1 (List.mem_append_left _ hmem)
  have := ma_invR_move (L.take i) ((L.drop (i+1)).take (j - i)) (L.drop (j+1)) L[i] hn
  rw [hm] at this
  unfold ma_rot
  conv_lhs => arg 1; arg 1; rw [e]
  exact this

theorem ma_rot_length (L : List ℕ) (i j : ℕ) (h : i < L.length) (hij : i ≤ j) (hj : j < L.length) :
    (ma_rot L i j h).length = L.length := by
  unfold ma_rot; simp; omega

theorem ma_rot_getD (L : List ℕ) (i j : ℕ) (h : i < L.length) (hij : i ≤ j) (hj : j < L.length)
    (t : ℕ) (ht : t < L.length) :
    (ma_rot L i j h).getD t 0 = L.getD (if t < i then t else if t < j then t + 1 else if t = j then i else t) 0 := by
  unfold ma_rot
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_take, List.length_drop,
    List.getElem?_take, List.getElem?_drop, List.getElem?_cons]
  by_cases h1 : t < i
  · simp [h1, Nat.min_def]; split_ifs <;> first | omega | rfl
  · by_cases h2 : t < j
    · simp only [h1, h2, if_false, if_true]
      split_ifs <;> first | omega | (congr 2; omega) | simp_all
    · by_cases h3 : t = j
      · subst h3; simp only [h1, lt_irrefl, if_false, if_true]
        split_ifs <;> first | omega | simp_all | (congr 2; omega)
      · simp only [h1, h2, h3, if_false]
        split_ifs <;> first | omega | (congr 2; omega) | simp_all

theorem ma_list_ext_getD (L L' : List ℕ) (hl : L.length = L'.length)
    (h : ∀ t < L.length, L.getD t 0 = L'.getD t 0) : L = L' := by
  apply List.ext_getElem hl
  intro t h1 h2
  have := h t h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

end ContiguousCake597.Approximate.MEM


namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

theorem ma_permList_length (R : Room d) : R.permList.length = d := by simp [Room.permList]

theorem ma_permList_getD (R : Room d) (t : ℕ) (h : t < d) : R.permList.getD t 0 = (R.π ⟨t, h⟩).val := by
  unfold Room.permList
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem ma_permList_nodup (R : Room d) : R.permList.Nodup := by
  unfold Room.permList
  apply List.Nodup.map _ (List.nodup_finRange d)
  intro a b hab; exact R.π.injective (Fin.ext hab)

theorem ma_permList_rot (R R' : Room d) (i j : ℕ) (hij : i ≤ j) (hj : j < d)
    (hσ : ∀ t (ht : t < d), R'.π ⟨t, ht⟩ =
      R.π ⟨if t < i then t else if t < j then t+1 else if t = j then i else t, by split_ifs <;> omega⟩) :
    R'.permList = ma_rot R.permList i j (by rw [ma_permList_length]; omega) := by
  apply ma_list_ext_getD
  · rw [ma_rot_length _ _ _ _ hij (by rw [ma_permList_length]; omega), ma_permList_length,
      ma_permList_length]
  · intro t ht
    rw [ma_permList_length] at ht
    rw [ma_rot_getD _ _ _ _ hij (by rw [ma_permList_length]; omega) t (by rw [ma_permList_length]; omega),
      ma_permList_getD _ _ ht, hσ t ht, ma_permList_getD]

theorem ma_permList_nbr0 (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) :
    (R.nbr 0).permList = ma_rot R.permList 0 (R.k - 1) (by rw [ma_permList_length]; omega) := by
  apply ma_permList_rot _ _ _ _ (by omega) (by omega)
  intro t ht
  rw [ma_nbr0 R h]
  simp only [Perm.mul_apply]
  congr 1; apply Fin.ext; rw [ma_cr_val]; simp only [Fin.val_mk]
  split_ifs <;> omega

theorem ma_permList_nbrm (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (j : ℕ) (hj0 : 1 ≤ j) (hj : j < R.k) :
    (R.nbr j).permList = ma_rot R.permList (j - 1) j (by rw [ma_permList_length]; omega) := by
  apply ma_permList_rot _ _ _ _ (by omega) (by omega)
  intro t ht
  rw [ma_nbrm R h j hj0 hj]
  simp only [Perm.mul_apply]
  congr 1
  apply Fin.ext
  rw [swap_apply_def]
  by_cases h1 : t = j - 1
  · rw [if_pos (Fin.ext h1)]; simp only [Fin.val_mk]; split_ifs <;> omega
  · by_cases h2 : t = j
    · rw [if_neg (fun e => h1 (by simpa [Fin.ext_iff] using e)), if_pos (Fin.ext h2)]
      simp only [Fin.val_mk]; split_ifs <;> omega
    · rw [if_neg (fun e => h1 (by simpa [Fin.ext_iff] using e)),
        if_neg (fun e => h2 (by simpa [Fin.ext_iff] using e))]
      simp only [Fin.val_mk]; split_ifs <;> omega

theorem ma_permList_up (M : ℕ) (R : Room d) (hk : R.k < d) :
    R.permList = ma_rot (R.up M).permList 0 R.k (by rw [ma_permList_length]; omega) := by
  apply ma_permList_rot _ _ _ _ (by omega) hk
  intro t ht
  rw [ma_up M R hk]
  simp only [Perm.mul_apply, Perm.inv_def]
  congr 1; apply Fin.ext; rw [ma_crs_val]
  dsimp only
  split_ifs <;> first | omega | contradiction

/-! ### facet identities -/

theorem ma_facet_nbr0 (lab : (Fin d → ℕ) → ℕ) (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) :
    (R.nbr 0).facetLabels lab R.k = R.facetLabels lab 0 := by
  have hk : (R.nbr 0).k = R.k := by rw [ma_nbr0 R h]
  rw [ma_facet_eq lab _ _ (by omega), ma_facet_eq lab _ _ (by omega), hk]
  simp only [Nat.sub_self, List.range'_zero, List.map_nil, List.append_nil, List.range_zero,
    List.nil_append, Nat.sub_zero, zero_add]
  rw [List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  simp only [Function.comp_apply]
  rw [ma_vert_nbr0 R h t (by omega), Nat.add_comm]

theorem ma_facet_nbrm (lab : (Fin d → ℕ) → ℕ) (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (j : ℕ)
    (hj0 : 1 ≤ j) (hj : j < R.k) :
    (R.nbr j).facetLabels lab j = R.facetLabels lab j := by
  have hk : (R.nbr j).k = R.k := by rw [ma_nbrm R h j hj0 hj]
  unfold Room.facetLabels
  rw [hk]
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_filter, decide_eq_true_eq] at ht
  rw [ma_vert_nbrm R h j hj0 hj t ht.2]

theorem ma_facet_up (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (R : Room d) (hk : R.k < d)
    (hfix : R.π ⟨R.k, hk⟩ = ⟨R.k, hk⟩) (hxM : R.x ⟨R.k, hk⟩ = M) (hM : 1 ≤ M) :
    (R.up M).facetLabels lab 0 = R.labels lab := by
  have hk' : (R.up M).k = R.k + 1 := by rw [ma_up M R hk]
  rw [ma_facet_eq lab _ _ (by omega), hk']
  simp only [List.range_zero, List.map_nil, List.nil_append, Nat.sub_zero, zero_add]
  unfold Room.labels
  rw [List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  simp only [Function.comp_apply]
  rw [Nat.add_comm, ma_vert_up M R hk hfix hxM hM t (by omega)]

/-! ### parity relations -/

theorem ma_par_eq (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j : ℕ) :
    R.par lab j = (ma_invR R.permList + j + ma_invR (R.facetLabels lab j)) % 2 := by
  unfold Room.par; rw [ma_inv_eq_invR, ma_inv_eq_invR]

theorem ma_par_nbr0 (lab : (Fin d → ℕ) → ℕ) (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) :
    ((R.nbr 0).par lab R.k + R.par lab 0) % 2 = 1 := by
  rw [ma_par_eq, ma_par_eq, ma_facet_nbr0 lab R h, ma_permList_nbr0 R h]
  have := ma_rot_parity R.permList 0 (R.k - 1) (by rw [ma_permList_length]; omega) (by omega)
    (by rw [ma_permList_length]; omega) (ma_permList_nodup R)
  omega

theorem ma_par_nbrm (lab : (Fin d → ℕ) → ℕ) (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (j : ℕ)
    (hj0 : 1 ≤ j) (hj : j < R.k) :
    ((R.nbr j).par lab j + R.par lab j) % 2 = 1 := by
  rw [ma_par_eq, ma_par_eq, ma_facet_nbrm lab R h j hj0 hj, ma_permList_nbrm R h j hj0 hj]
  have := ma_rot_parity R.permList (j - 1) j (by rw [ma_permList_length]; omega) (by omega)
    (by rw [ma_permList_length]; omega) (ma_permList_nodup R)
  omega

/-- Two doors carrying the same label have opposite parities. -/
theorem ma_par_dup (lab : (Fin d → ℕ) → ℕ) (R : Room d) (a b : ℕ) (hab : a < b) (hb : b ≤ R.k)
    (heq : lab (R.vert a) = lab (R.vert b))
    (hn : lab (R.vert a) ∉ (List.range' (a+1) (b-1-a)).map (fun t => lab (R.vert t))) :
    (R.par lab a + R.par lab b) % 2 = 1 := by
  rw [ma_par_eq, ma_par_eq, ma_facet_eq lab R a (by omega), ma_facet_eq lab R b hb]
  have e1 : List.range' (a+1) (R.k - a) = List.range' (a+1) (b-1-a) ++ b :: List.range' (b+1) (R.k-b) := by
    have := @List.range'_append (a+1) (b-1-a) (R.k-b+1) 1
    rw [show a + 1 + 1 * (b-1-a) = b by omega, show b-1-a + (R.k-b+1) = R.k - a by omega,
      List.range'_succ] at this
    exact this.symm
  have e2 : List.range b = List.range a ++ a :: List.range' (a+1) (b-1-a) := by
    have := ma_range_split (b-1) a (by omega)
    rwa [show b - 1 + 1 = b by omega] at this
  rw [e1, e2]
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  have := ma_invR_move ((List.range a).map fun t => lab (R.vert t))
    ((List.range' (a+1) (b-1-a)).map fun t => lab (R.vert t))
    ((List.range' (b+1) (R.k-b)).map fun t => lab (R.vert t)) (lab (R.vert a)) hn
  rw [heq] at this ⊢
  simp only [List.length_map, List.length_range'] at this
  omega

/-- The up move: door 0 of `R.up M` has the same parity as door `jstar` of `R`. -/
theorem ma_par_up (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (R : Room d) (hk : R.k < d)
    (hfix : R.π ⟨R.k, hk⟩ = ⟨R.k, hk⟩) (hxM : R.x ⟨R.k, hk⟩ = M) (hM : 1 ≤ M)
    (js : ℕ) (hjs : js ≤ R.k) (hlab : lab (R.vert js) = R.k)
    (hle : ∀ t ≤ R.k, lab (R.vert t) ≤ R.k) (hnk : R.k ∉ R.facetLabels lab js) :
    (R.up M).par lab 0 = R.par lab js := by
  rw [ma_par_eq, ma_par_eq, ma_facet_up M lab R hk hfix hxM hM, ma_permList_up M R hk]
  have hrot := ma_rot_parity (R.up M).permList 0 R.k (by rw [ma_permList_length]; omega) (by omega)
    (by rw [ma_permList_length]; omega) (ma_permList_nodup _)
  rw [ma_facet_eq lab R js hjs] at hnk ⊢
  unfold Room.labels
  rw [ma_range_split R.k js hjs]
  simp only [List.map_append, List.map_cons]
  rw [hlab]
  set A := (List.range js).map fun t => lab (R.vert t)
  set B := (List.range' (js+1) (R.k-js)).map fun t => lab (R.vert t)
  have hnB : R.k ∉ B := fun hm => hnk (List.mem_append_right _ hm)
  have hmv := ma_invR_move A B [] R.k hnB
  simp only [List.append_nil] at hmv
  have hmax : ma_invR (A ++ (B ++ [R.k])) = ma_invR (A ++ B) := by
    rw [← List.append_assoc]
    apply ma_invR_append_max
    intro x hx
    simp only [A, B, List.mem_append, List.mem_map, List.mem_range, List.mem_range'] at hx
    rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> exact hle t (by omega)
  rw [hmax] at hmv
  have hBl : B.length = R.k - js := by simp [B]
  rw [hBl] at hmv
  omega

end ContiguousCake597.Approximate.MEM


namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

theorem ma_facet_length (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j : ℕ) (hj : j ≤ R.k) :
    (R.facetLabels lab j).length = R.k := by
  rw [ma_facet_eq lab R j hj]; simp; omega

theorem ma_mem_facet (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j c : ℕ) :
    c ∈ R.facetLabels lab j ↔ ∃ t ≤ R.k, t ≠ j ∧ lab (R.vert t) = c := by
  unfold Room.facetLabels
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, h3⟩; exact ⟨t, by omega, h2, h3⟩
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, ⟨by omega, h2⟩, h3⟩

theorem ma_mem_labels (lab : (Fin d → ℕ) → ℕ) (R : Room d) (c : ℕ) :
    c ∈ R.labels lab ↔ ∃ t ≤ R.k, lab (R.vert t) = c := by
  unfold Room.labels
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, h1, h3⟩; exact ⟨t, by omega, h3⟩
  · rintro ⟨t, h1, h3⟩; exact ⟨t, by omega, h3⟩

theorem ma_isDoor_iff (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j : ℕ) :
    R.IsDoor lab j = true ↔ j ≤ R.k ∧ ∀ c < R.k, ∃ t ≤ R.k, t ≠ j ∧ lab (R.vert t) = c := by
  unfold Room.IsDoor
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hj, hp⟩
    refine ⟨hj, fun c hc => ?_⟩
    rw [← ma_mem_facet]
    exact hp.symm.subset (List.mem_range.2 hc)
  · rintro ⟨hj, hc⟩
    refine ⟨hj, ?_⟩
    have hsub : List.range R.k ⊆ R.facetLabels lab j := by
      intro c hcm
      rw [ma_mem_facet]; exact hc c (List.mem_range.1 hcm)
    have := (List.subperm_of_subset List.nodup_range hsub).perm_of_length_le
      (by rw [ma_facet_length lab R j hj, List.length_range])
    exact this.symm

theorem ma_door_inj (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j : ℕ) (hd : R.IsDoor lab j = true)
    (s t : ℕ) (hs : s ≤ R.k) (ht : t ≤ R.k) (hsj : s ≠ j) (htj : t ≠ j)
    (he : lab (R.vert s) = lab (R.vert t)) : s = t := by
  unfold Room.IsDoor at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  have hn : (R.facetLabels lab j).Nodup := hd.2.nodup_iff.2 List.nodup_range
  unfold Room.facetLabels at hn
  apply List.inj_on_of_nodup_map hn
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, hsj⟩
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, htj⟩
  · exact he

theorem ma_door_not_mem (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j : ℕ) (hd : R.IsDoor lab j = true) :
    R.k ∉ R.facetLabels lab j := by
  unfold Room.IsDoor at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  intro h; have := hd.2.subset h; simp at this

/-! ### case A: label `k` present -/

theorem ma_jstar_spec (lab : (Fin d → ℕ) → ℕ) (R : Room d) (h : R.k ∈ R.labels lab) :
    R.jstar lab ≤ R.k ∧ lab (R.vert (R.jstar lab)) = R.k := by
  unfold Room.jstar
  rw [ma_mem_labels] at h
  obtain ⟨t, ht, hl⟩ := h
  have hne : (List.range (R.k+1)).filter (fun j => decide (lab (R.vert j) = R.k)) ≠ [] := by
    intro he
    rw [List.filter_eq_nil_iff] at he
    exact he t (List.mem_range.2 (by omega)) (by simp [hl])
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  rw [hal]
  have hm : a ∈ (List.range (R.k+1)).filter (fun j => decide (lab (R.vert j) = R.k)) := by
    rw [hal]; simp
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
  simp only [List.headD_cons]
  exact ⟨by omega, hm.2⟩

theorem ma_caseA_door (lab : (Fin d → ℕ) → ℕ) (R : Room d) (hval : ∀ c < R.k, c ∈ R.labels lab)
    (js : ℕ) (hjs : js ≤ R.k) (hl : lab (R.vert js) = R.k) : R.IsDoor lab js = true := by
  rw [ma_isDoor_iff]
  refine ⟨hjs, fun c hc => ?_⟩
  obtain ⟨t, ht, htc⟩ := (ma_mem_labels lab R c).1 (hval c hc)
  refine ⟨t, ht, ?_, htc⟩
  rintro rfl; omega

theorem ma_caseA_unique (lab : (Fin d → ℕ) → ℕ) (R : Room d)
    (js : ℕ) (hjs : js ≤ R.k) (hl : lab (R.vert js) = R.k) (j : ℕ) (hd : R.IsDoor lab j = true) :
    j = js := by
  by_contra hne
  have hj := ((ma_isDoor_iff lab R j).1 hd)
  have hsub : List.range (R.k + 1) ⊆ R.facetLabels lab j := by
    intro c hc
    rw [List.mem_range] at hc
    rw [ma_mem_facet]
    by_cases hck : c < R.k
    · exact hj.2 c hck
    · exact ⟨js, hjs, fun e => hne e.symm, by rw [hl]; omega⟩
  have := (List.subperm_of_subset List.nodup_range hsub).length_le
  rw [ma_facet_length lab R j hj.1, List.length_range] at this
  omega

/-! ### case B: label `k` absent -/

theorem ma_caseB (lab : (Fin d → ℕ) → ℕ) (R : Room d) (hval : ∀ c < R.k, c ∈ R.labels lab)
    (hle : ∀ t ≤ R.k, lab (R.vert t) ≤ R.k) (hk : R.k ∉ R.labels lab) :
    ∃ a b, a < b ∧ b ≤ R.k ∧ lab (R.vert a) = lab (R.vert b) ∧
      R.IsDoor lab a = true ∧ R.IsDoor lab b = true ∧
      (∀ j, R.IsDoor lab j = true → j = a ∨ j = b) ∧
      lab (R.vert a) ∉ (List.range' (a+1) (b-1-a)).map (fun t => lab (R.vert t)) := by
  -- a duplicate exists
  have hnd : ¬ (R.labels lab).Nodup := by
    intro hn
    have hsub : R.labels lab ⊆ List.range R.k := by
      intro c hc
      have hc' := hc
      rw [ma_mem_labels] at hc'
      obtain ⟨t, ht, rfl⟩ := hc'
      have := hle t ht
      rw [List.mem_range]
      rcases Nat.lt_or_ge (lab (R.vert t)) R.k with h | h
      · exact h
      · exact absurd (by rw [show R.k = lab (R.vert t) by omega]; exact hc) hk
    have := (List.subperm_of_subset hn hsub).length_le
    simp [Room.labels] at this
  have hex : ∃ a b, a < b ∧ b ≤ R.k ∧ lab (R.vert a) = lab (R.vert b) := by
    by_contra hno
    push Not at hno
    apply hnd
    unfold Room.labels
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    simp only [List.mem_range] at hx hy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (hno x y h (by omega))
    · exact h
    · exact absurd hxy.symm (hno y x h (by omega))
  obtain ⟨a, b, hab, hb, he⟩ := hex
  have hdoor : ∀ j, j = a ∨ j = b → R.IsDoor lab j = true := by
    intro j hj
    rw [ma_isDoor_iff]
    refine ⟨by omega, fun c hc => ?_⟩
    obtain ⟨t, ht, htc⟩ := (ma_mem_labels lab R c).1 (hval c hc)
    by_cases htj : t = j
    · rcases hj with rfl | rfl
      · exact ⟨b, hb, by omega, by rw [← he, ← htc, htj]⟩
      · exact ⟨a, by omega, by omega, by rw [he, ← htc, htj]⟩
    · exact ⟨t, ht, htj, htc⟩
  refine ⟨a, b, hab, hb, he, hdoor a (Or.inl rfl), hdoor b (Or.inr rfl), ?_, ?_⟩
  · intro j hj
    by_contra hne
    push Not at hne
    have := ma_door_inj lab R j hj a b (by omega) hb (Ne.symm hne.1) (Ne.symm hne.2) he
    omega
  · intro hm
    simp only [List.mem_map, List.mem_range'] at hm
    obtain ⟨t, ⟨i, hi, rfl⟩, ht⟩ := hm
    have := ma_door_inj lab R b (hdoor b (Or.inr rfl)) a (a+1+1*i) (by omega) (by omega) (by omega)
      (by omega) ht.symm
    omega

end ContiguousCake597.Approximate.MEM


namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

theorem ma_mono_iff (y : Fin d → ℕ) :
    Monotone y ↔ ∀ i (h : i + 1 < d), y ⟨i, by omega⟩ ≤ y ⟨i+1, h⟩ := by
  constructor
  · intro hm i h; apply hm; simp [Fin.le_def]
  · intro hs
    have key : ∀ n a (ha : a + n < d), y ⟨a, by omega⟩ ≤ y ⟨a + n, ha⟩ := by
      intro n
      induction n with
      | zero => intro a ha; exact le_rfl
      | succ n ih =>
        intro a ha
        exact le_trans (ih a (by omega)) (hs (a+n) (by omega))
    intro a b hab
    have := key (b.val - a.val) a.val (by have := b.2; rw [Fin.le_def] at hab; omega)
    have e : (⟨a.val + (b.val - a.val), by have := b.2; rw [Fin.le_def] at hab; omega⟩ : Fin d) = b := by
      apply Fin.ext; simp; rw [Fin.le_def] at hab; omega
    rw [e] at this; exact this

theorem ma_cut_succ (M : ℕ) (y : Fin d → ℕ) (i : ℕ) (h : i < d) : cut M y (i+1) = y ⟨i, h⟩ := by
  unfold cut; rw [dif_pos ⟨by omega, by omega⟩]; simp

theorem ma_cut_zero (M : ℕ) (y : Fin d → ℕ) : cut M y 0 = 0 := by
  unfold cut; simp

theorem ma_cut_last (M : ℕ) (y : Fin d → ℕ) : cut M y (d+1) = M := by
  unfold cut; rw [dif_neg (by omega), if_neg (by omega)]

theorem ma_vert_pi (R : Room d) (a : Fin d) (t : ℕ) :
    R.vert t (R.π a) = R.x (R.π a) + if a.val < t then 1 else 0 := by
  simp [Room.vert]

theorem ma_vert_mono_t (R : Room d) (t t' : ℕ) (h : t ≤ t') (i : Fin d) : R.vert t i ≤ R.vert t' i := by
  simp only [Room.vert]; split_ifs <;> omega

theorem ma_vert_high (M : ℕ) (R : Room d) (hfix : ∀ i : Fin d, R.k ≤ i.val → R.x i = M ∧ R.π i = i)
    (i : Fin d) (hi : R.k ≤ i.val) (t : ℕ) (ht : t ≤ R.k) : R.vert t i = M := by
  have hf : ∀ i : Fin d, R.k ≤ i.val → R.π i = i := fun i h => (hfix i h).2
  simp only [Room.vert, ma_pisymm_fix hf i hi, (hfix i hi).1]
  rw [if_neg (by omega)]; rfl

section geo
variable (M : ℕ) (lab : (Fin d → ℕ) → ℕ)

theorem ma_label_le (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab) (t : ℕ) (ht : t ≤ R.k) :
    lab (R.vert t) ≤ R.k := by
  obtain ⟨hk, hfix, hΔ, -⟩ := hV
  obtain ⟨hld, hne⟩ := hB _ (hΔ t ht)
  by_contra hc
  push Not at hc
  apply hne (lab (R.vert t)) hld _ rfl
  have e1 : cut M (R.vert t) (lab (R.vert t)) = M := by
    have := ma_cut_succ M (R.vert t) (lab (R.vert t) - 1) (by omega)
    rw [show lab (R.vert t) - 1 + 1 = lab (R.vert t) by omega] at this
    rw [this, ma_vert_high M R hfix _ (by simp; omega) t ht]
  rw [e1]
  by_cases hd : lab (R.vert t) < d
  · rw [ma_cut_succ M _ _ hd, ma_vert_high M R hfix _ (by simp; omega) t ht]
  · rw [show lab (R.vert t) = d by omega, ma_cut_last]

theorem ma_fin_ne (a b : Fin d) (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg Fin.val e)

theorem ma_inDelta_update_succ (u : Fin d → ℕ) (hu : InDelta M u) (p : Fin d)
    (h1 : ∀ h : p.val + 1 < d, u p + 1 ≤ u ⟨p.val + 1, h⟩) (h2 : u p + 1 ≤ M) :
    InDelta M (Function.update u p (u p + 1)) := by
  obtain ⟨hm, hle⟩ := hu
  rw [ma_mono_iff] at hm
  refine ⟨?_, ?_⟩
  · rw [ma_mono_iff]
    intro i h
    have hmi := hm i h
    by_cases hi : i = p.val
    · have e : (⟨i, by omega⟩ : Fin d) = p := Fin.ext hi
      have hne : (⟨i+1, h⟩ : Fin d) ≠ p := ma_fin_ne _ _ (by simp; omega)
      rw [e, Function.update_self, Function.update_of_ne hne]
      have := h1 (by omega); subst hi; exact this
    · have hne : (⟨i, by omega⟩ : Fin d) ≠ p := ma_fin_ne _ _ (by simp; omega)
      rw [Function.update_of_ne hne]
      by_cases hi' : i + 1 = p.val
      · have e : (⟨i+1, h⟩ : Fin d) = p := Fin.ext hi'
        rw [e, Function.update_self]
        rw [e] at hmi; omega
      · have hne' : (⟨i+1, h⟩ : Fin d) ≠ p := ma_fin_ne _ _ (by simp; omega)
        rw [Function.update_of_ne hne']; exact hmi
  · intro i
    by_cases hi : i = p
    · subst hi; rw [Function.update_self]; exact h2
    · rw [Function.update_of_ne hi]; exact hle i

theorem ma_inDelta_update_pred (u : Fin d → ℕ) (hu : InDelta M u) (q : Fin d)
    (h1 : ∀ h : 1 ≤ q.val, u ⟨q.val - 1, by omega⟩ + 1 ≤ u q) :
    InDelta M (Function.update u q (u q - 1)) := by
  obtain ⟨hm, hle⟩ := hu
  rw [ma_mono_iff] at hm
  refine ⟨?_, ?_⟩
  · rw [ma_mono_iff]
    intro i h
    have hmi := hm i h
    by_cases hi : i + 1 = q.val
    · have e : (⟨i+1, h⟩ : Fin d) = q := Fin.ext hi
      have hne : (⟨i, by omega⟩ : Fin d) ≠ q := ma_fin_ne _ _ (by simp; omega)
      rw [e, Function.update_self, Function.update_of_ne hne]
      have := h1 (by omega)
      have e2 : (⟨q.val - 1, by omega⟩ : Fin d) = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
      rw [e2] at this; omega
    · have hne : (⟨i+1, h⟩ : Fin d) ≠ q := ma_fin_ne _ _ (by simp; omega)
      rw [Function.update_of_ne hne]
      by_cases hi' : i = q.val
      · have e : (⟨i, by omega⟩ : Fin d) = q := Fin.ext hi'
        rw [e, Function.update_self]
        rw [e] at hmi; omega
      · have hne' : (⟨i, by omega⟩ : Fin d) ≠ q := ma_fin_ne _ _ (by simp; omega)
        rw [Function.update_of_ne hne']; exact hmi
  · intro i
    by_cases hi : i = q
    · subst hi; rw [Function.update_self]; have := hle i; omega
    · rw [Function.update_of_ne hi]; exact hle i

/-- Pivot through door 0 (not the down-door) stays in Δ. -/
theorem ma_geo0 (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab) (h1 : 1 ≤ R.k)
    (hd0 : R.IsDoor lab 0 = true)
    (hnd : ¬ (R.π ⟨0, by have := hV.1; omega⟩ = ⟨R.k - 1, by have := hV.1; omega⟩ ∧
      R.x ⟨R.k - 1, by have := hV.1; omega⟩ + 1 = M)) :
    InDelta M ((R.nbr 0).vert R.k) := by
  have hkd := hV.1
  have h : 1 ≤ R.k ∧ R.k ≤ d := ⟨h1, hkd⟩
  have hfix := hV.2.1
  have hΔ := hV.2.2.1
  have hf : ∀ i : Fin d, R.k ≤ i.val → R.π i = i := fun i h => (hfix i h).2
  rw [ma_vert_nbr0_last R h]
  set p := R.π ⟨0, by omega⟩ with hp
  have hplt : p.val < R.k := (ma_pi_lt hf ⟨0, by omega⟩).1 (by simp; omega)
  have hup : R.vert R.k p = R.x p + 1 := by rw [hp, ma_vert_pi]; simp; omega
  have hdoor := ((ma_isDoor_iff lab R 0).1 hd0).2
  have hsdown : ∀ (e : p.val = R.k - 1), R.x p + 1 = M → False := by
    intro e hx; apply hnd
    have : p = ⟨R.k - 1, by omega⟩ := Fin.ext e
    refine ⟨this, ?_⟩; rw [← this]; exact hx
  apply ma_inDelta_update_succ M _ (hΔ R.k le_rfl)
  · intro hpd
    by_contra hc
    push Not at hc
    have hmono := (hΔ R.k le_rfl).1
    have hm1 : R.vert R.k p ≤ R.vert R.k ⟨p.val + 1, hpd⟩ := hmono (by simp [Fin.le_def])
    by_cases hpk : p.val + 1 < R.k
    · obtain ⟨t, ht, ht0, hlt⟩ := hdoor (p.val + 1) hpk
      have hy := hΔ t ht
      have e1 : R.vert t p = R.x p + 1 := by rw [hp, ma_vert_pi]; simp; omega
      have e2 := ma_vert_mono_t R t R.k ht ⟨p.val + 1, hpd⟩
      have e3 : R.vert t p ≤ R.vert t ⟨p.val + 1, hpd⟩ := hy.1 (by simp [Fin.le_def])
      apply (hB _ hy).2 (p.val + 1) (by omega) _ hlt
      rw [ma_cut_succ M _ _ (by omega), ma_cut_succ M _ _ hpd]
      simp only [Fin.eta]
      omega
    · have hpk' : p.val = R.k - 1 := by omega
      have := ma_vert_high M R hfix ⟨p.val + 1, hpd⟩ (by simp; omega) R.k le_rfl
      exact hsdown hpk' (by omega)
  · by_cases hpd : p.val + 1 < d
    · by_contra hc
      push Not at hc
      -- reuse the first part
      have hmono := (hΔ R.k le_rfl).1
      have hle := (hΔ R.k le_rfl).2 ⟨p.val + 1, hpd⟩
      have hm1 : R.vert R.k p ≤ R.vert R.k ⟨p.val + 1, hpd⟩ := hmono (by simp [Fin.le_def])
      by_cases hpk : p.val + 1 < R.k
      · obtain ⟨t, ht, ht0, hlt⟩ := hdoor (p.val + 1) hpk
        have hy := hΔ t ht
        have e1 : R.vert t p = R.x p + 1 := by rw [hp, ma_vert_pi]; simp; omega
        have e2 := ma_vert_mono_t R t R.k ht ⟨p.val + 1, hpd⟩
        have e3 : R.vert t p ≤ R.vert t ⟨p.val + 1, hpd⟩ := hy.1 (by simp [Fin.le_def])
        apply (hB _ hy).2 (p.val + 1) (by omega) _ hlt
        rw [ma_cut_succ M _ _ (by omega), ma_cut_succ M _ _ hpd]
        simp only [Fin.eta]
        omega
      · have hpk' : p.val = R.k - 1 := by omega
        have := ma_vert_high M R hfix ⟨p.val + 1, hpd⟩ (by simp; omega) R.k le_rfl
        exact hsdown hpk' (by omega)
    · by_contra hc
      push Not at hc
      have hle := (hΔ R.k le_rfl).2 p
      exact hsdown (by have := p.2; omega) (by omega)

/-- Pivot through door k stays in Δ (and the decremented coordinate is positive). -/
theorem ma_geok (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab) (h1 : 1 ≤ R.k)
    (hdk : R.IsDoor lab R.k = true) :
    1 ≤ R.x (R.π ⟨R.k - 1, by have := hV.1; omega⟩) ∧ InDelta M ((R.nbr R.k).vert 0) := by
  have hkd := hV.1
  have h : 1 ≤ R.k ∧ R.k ≤ d := ⟨h1, hkd⟩
  have hfix := hV.2.1
  have hΔ := hV.2.2.1
  have hf : ∀ i : Fin d, R.k ≤ i.val → R.π i = i := fun i h => (hfix i h).2
  have hdoor := ((ma_isDoor_iff lab R R.k).1 hdk).2
  have hqlt : (R.π ⟨R.k - 1, by omega⟩).val < R.k := (ma_pi_lt hf ⟨R.k - 1, by omega⟩).1 (by simp; omega)
  have hvq : ∀ t, t ≤ R.k - 1 → R.vert t (R.π ⟨R.k - 1, by omega⟩) = R.x (R.π ⟨R.k - 1, by omega⟩) := by
    intro t ht; rw [ma_vert_pi]; simp; omega
  have hx0 : ∀ i, R.vert 0 i = R.x i := by intro i; simp [Room.vert]
  generalize hq : R.π ⟨R.k - 1, by omega⟩ = q at hqlt hvq ⊢
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨t, ht, htk, hl0⟩ := hdoor 0 (by omega)
    have hy := hΔ t ht
    have e1 := hvq t (by omega)
    have e3 : R.vert t ⟨0, by omega⟩ ≤ R.vert t q := hy.1 (by simp [Fin.le_def])
    apply (hB _ hy).2 0 (by omega) _ hl0
    rw [ma_cut_zero, ma_cut_succ M _ 0 (by omega)]
    omega
  · rw [ma_vert_nbrk_zero R h, hq]
    apply ma_inDelta_update_pred M _ (hΔ 0 (by omega))
    intro hq1
    by_contra hc
    push Not at hc
    have hm0 : R.vert 0 ⟨q.val - 1, by omega⟩ ≤ R.vert 0 q := (hΔ 0 (by omega)).1 (by simp [Fin.le_def])
    obtain ⟨t, ht, htk, hlq⟩ := hdoor q.val hqlt
    have hy := hΔ t ht
    have e1 := hvq t (by omega)
    have e2 := ma_vert_mono_t R 0 t (by omega) ⟨q.val - 1, by omega⟩
    have e3 : R.vert t ⟨q.val - 1, by omega⟩ ≤ R.vert t q := hy.1 (by simp [Fin.le_def])
    apply (hB _ hy).2 q.val (by omega) _ hlq
    have ec := ma_cut_succ M (R.vert t) (q.val - 1) (by omega)
    rw [show q.val - 1 + 1 = q.val by omega] at ec
    rw [ec, ma_cut_succ M _ _ q.2]
    simp only [Fin.eta]
    rw [hx0 q] at hc hm0
    omega

/-- Pivot through a middle door stays in Δ. -/
theorem ma_geom (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab) (j : ℕ) (hj0 : 1 ≤ j)
    (hj : j < R.k) (hd : R.IsDoor lab j = true) :
    InDelta M ((R.nbr j).vert j) := by
  have hkd := hV.1
  have h : 1 ≤ R.k ∧ R.k ≤ d := ⟨by omega, hkd⟩
  have hfix := hV.2.1
  have hΔ := hV.2.2.1
  have hf : ∀ i : Fin d, R.k ≤ i.val → R.π i = i := fun i h => (hfix i h).2
  have hdoor := ((ma_isDoor_iff lab R j).1 hd).2
  rw [ma_vert_nbrm_j R h j hj0 hj]
  set q := R.π ⟨j, by omega⟩ with hq
  have huq : R.vert (j-1) q = R.x q := by
    rw [hq, ma_vert_pi]; have : ¬ (j < j - 1) := by omega
    simp [this]
  have hwq : R.vert (j+1) q = R.x q + 1 := by rw [hq, ma_vert_pi]; simp
  apply ma_inDelta_update_succ M _ (hΔ (j-1) (by omega))
  · intro hqd
    by_contra hc
    push Not at hc
    set r : Fin d := ⟨q.val + 1, hqd⟩ with hr
    have hu := (hΔ (j-1) (by omega)).1 (show q ≤ r by simp [Fin.le_def, hr])
    have hw := (hΔ (j+1) (by omega)).1 (show q ≤ r by simp [Fin.le_def, hr])
    have hsr : R.π.symm r ≠ ⟨j, by omega⟩ := by
      intro e; rw [ma_pisymm_eq_iff] at e; rw [← hq] at e
      have := congrArg Fin.val e; simp [hr] at this
    have hur : R.vert (j-1) r = R.x r + if (R.π.symm r).val < j - 1 then 1 else 0 := rfl
    have hwr : R.vert (j+1) r = R.x r + if (R.π.symm r).val < j + 1 then 1 else 0 := rfl
    have hsr' : (R.π.symm r).val ≠ j := fun e => hsr (Fin.ext e)
    by_cases hs : (R.π.symm r).val = j - 1
    · -- the bad case: piece q+1 is empty on facet j
      have hrlt : r.val < R.k := by
        have := (ma_pisymm_lt hf r).2 (by omega); exact this
      obtain ⟨t, ht, htj, hlr⟩ := hdoor r.val hrlt
      have hy := hΔ t ht
      have hvr : R.vert t r = R.x r + if (R.π.symm r).val < t then 1 else 0 := rfl
      have hvq : R.vert t q = R.x q + if j < t then 1 else 0 := by rw [hq, ma_vert_pi]
      apply (hB _ hy).2 r.val (by omega) _ hlr
      rw [show r.val = q.val + 1 by simp [hr], ma_cut_succ M _ _ (by omega), ma_cut_succ M _ _ hqd]
      rw [hs] at hur hvr
      rw [huq, hur] at hc hu
      rw [hvr, hvq]
      split_ifs at * <;> omega
    · rw [huq, hur] at hc hu
      rw [hwq, hwr] at hw
      split_ifs at * <;> omega
  · rw [huq]
    have := (hΔ (j+1) (by omega)).2 q
    omega

end geo
end ContiguousCake597.Approximate.MEM


namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

theorem ma_par_lt (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j : ℕ) : R.par lab j < 2 :=
  Nat.mod_lt _ (by norm_num)

theorem ma_mem_conns (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (R : Room d) (c : ℕ × Option (Room d)) :
    c ∈ R.conns M lab ↔ (∃ j, R.IsDoor lab j = true ∧ c = (R.par lab j, R.target M j)) ∨
      (R.k < d ∧ R.k ∈ R.labels lab ∧ c = (1 - R.par lab (R.jstar lab), some (R.up M))) := by
  unfold Room.conns
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro (⟨j, ⟨_, hj⟩, rfl⟩ | h)
    · exact Or.inl ⟨j, hj, rfl⟩
    · right
      split_ifs at h with hc
      · simp only [List.mem_singleton] at h; exact ⟨hc.1, hc.2, h⟩
      · simp at h
  · rintro (⟨j, hj, rfl⟩ | ⟨h1, h2, rfl⟩)
    · left; refine ⟨j, ⟨?_, hj⟩, rfl⟩; have := ((ma_isDoor_iff lab R j).1 hj).1; omega
    · right; rw [if_pos ⟨h1, h2⟩]; simp

theorem ma_find_unique (l : List (ℕ × Option (Room d))) (p : ℕ) (e : ℕ × Option (Room d))
    (hu : ∀ c ∈ l, c.1 = p → c = e) (he : e ∈ l) (hp : e.1 = p) :
    l.find? (fun c => decide (c.1 = p)) = some e := by
  cases h : l.find? (fun c => decide (c.1 = p)) with
  | none =>
    exact absurd (by simp [hp]) (List.find?_eq_none.1 h e he)
  | some c =>
    have hc := List.mem_of_find?_eq_some h
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rw [hu c hc this]

theorem ma_target_zero (M : ℕ) (R : Room d) (h : R.k = 0) (j : ℕ) : R.target M j = none := by
  unfold Room.target; rw [dif_pos h]

theorem ma_target_down (M : ℕ) (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d)
    (hπ0 : R.π ⟨0, by omega⟩ = ⟨R.k - 1, by omega⟩) (hx : R.x ⟨R.k - 1, by omega⟩ + 1 = M) :
    R.target M 0 = some (ma_down R) := by
  unfold Room.target; rw [dif_neg (by omega), dif_pos h.2, if_pos ⟨rfl, hπ0, hx⟩]; rfl

theorem ma_target_nbr (M : ℕ) (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (j : ℕ)
    (hnd : ¬ (j = 0 ∧ R.π ⟨0, by omega⟩ = ⟨R.k - 1, by omega⟩ ∧ R.x ⟨R.k - 1, by omega⟩ + 1 = M)) :
    R.target M j = some (R.nbr j) := by
  unfold Room.target; rw [dif_neg (by omega), dif_pos h.2, if_neg hnd]

theorem ma_target_some (M : ℕ) (R : Room d) (h : 1 ≤ R.k ∧ R.k ≤ d) (j : ℕ) :
    R.target M j ≠ none := by
  unfold Room.target; rw [dif_neg (by omega), dif_pos h.2]; split_ifs <;> simp

theorem ma_R0_valid (M : ℕ) (lab : (Fin d → ℕ) → ℕ) : (R0 d M).Valid M lab := by
  refine ⟨Nat.zero_le _, fun i _ => ⟨rfl, rfl⟩, fun j hj => ?_, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  have hj0 : j = 0 := by simp [R0] at hj; omega
  subst hj0
  refine ⟨fun a b _ => by simp [Room.vert, R0], fun i => by simp [Room.vert, R0]⟩

theorem ma_valid_k0 (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (R : Room d) (hV : R.Valid M lab) (h : R.k = 0) :
    R = R0 d M := by
  have hfix := hV.2.1
  obtain ⟨k, x, π⟩ := R
  simp only at h hfix
  subst h
  unfold R0
  congr
  · funext i; exact (hfix i (Nat.zero_le _)).1
  · ext i; simp [(hfix i (Nat.zero_le _)).2]

theorem ma_invR_sorted (l : List ℕ) (h : l.Pairwise (· < ·)) : ma_invR l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [ma_invR_cons, ih h.2, List.countP_eq_zero.2]
    intro b hb; have := h.1 b hb; simp; omega

theorem ma_par_R0 (M : ℕ) (lab : (Fin d → ℕ) → ℕ) : (R0 d M).par lab 0 = 0 := by
  rw [ma_par_eq]
  have h1 : (R0 d M).facetLabels lab 0 = [] := by
    unfold Room.facetLabels; simp [R0]
  have h2 : ma_invR (R0 d M).permList = 0 := by
    apply ma_invR_sorted
    unfold Room.permList R0
    simp only [Perm.coe_one, id_eq]
    rw [List.pairwise_map]
    exact List.pairwise_lt_finRange d
  rw [h1, h2]; rfl

end ContiguousCake597.Approximate.MEM


namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

section val
variable (M : ℕ) (lab : (Fin d → ℕ) → ℕ)

theorem ma_valid_nbr0 (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab) (h1 : 1 ≤ R.k)
    (hd0 : R.IsDoor lab 0 = true)
    (hnd : ¬ (R.π ⟨0, by have := hV.1; omega⟩ = ⟨R.k - 1, by have := hV.1; omega⟩ ∧
      R.x ⟨R.k - 1, by have := hV.1; omega⟩ + 1 = M)) :
    (R.nbr 0).Valid M lab := by
  have h : 1 ≤ R.k ∧ R.k ≤ d := ⟨h1, hV.1⟩
  have hfix := hV.2.1
  have hΔ := hV.2.2.1
  have hf : ∀ i : Fin d, R.k ≤ i.val → R.π i = i := fun i h => (hfix i h).2
  have hk' : (R.nbr 0).k = R.k := by rw [ma_nbr0 R h]
  have ex : (R.nbr 0).x = Function.update R.x (R.π ⟨0, by omega⟩) (R.x (R.π ⟨0, by omega⟩) + 1) := by
    rw [ma_nbr0 R h]
  have eπ : (R.nbr 0).π = R.π * Fin.cycleRange ⟨R.k - 1, by omega⟩ := by rw [ma_nbr0 R h]
  have hdoor := ((ma_isDoor_iff lab R 0).1 hd0).2
  refine ⟨by rw [hk']; exact hV.1, fun i hi => ?_, fun t ht => ?_, fun c hc => ?_⟩
  · rw [hk'] at hi
    have hne : i ≠ R.π ⟨0, by omega⟩ := by
      intro e; have := (ma_pi_lt hf ⟨0, by omega⟩).1 (by simp; omega); rw [← e] at this; omega
    refine ⟨by rw [ex, Function.update_of_ne hne]; exact (hfix i hi).1, ?_⟩
    rw [eπ, Perm.mul_apply]
    have : Fin.cycleRange ⟨R.k - 1, by omega⟩ i = i := Fin.ext (by rw [ma_cr_val]; dsimp only; split_ifs <;> omega)
    rw [this]; exact (hfix i hi).2
  · rw [hk'] at ht
    by_cases htk : t = R.k
    · subst htk; exact ma_geo0 M lab hB R hV h1 hd0 hnd
    · rw [ma_vert_nbr0 R h t (by omega)]; exact hΔ _ (by omega)
  · rw [hk'] at hc
    obtain ⟨t, ht, ht0, htc⟩ := hdoor c hc
    rw [ma_mem_labels]
    refine ⟨t - 1, by rw [hk']; omega, ?_⟩
    rw [ma_vert_nbr0 R h (t-1) (by omega), show t - 1 + 1 = t by omega]; exact htc

theorem ma_valid_nbrk (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab) (h1 : 1 ≤ R.k)
    (hdk : R.IsDoor lab R.k = true) : (R.nbr R.k).Valid M lab := by
  have h : 1 ≤ R.k ∧ R.k ≤ d := ⟨h1, hV.1⟩
  have hfix := hV.2.1
  have hΔ := hV.2.2.1
  have hf : ∀ i : Fin d, R.k ≤ i.val → R.π i = i := fun i h => (hfix i h).2
  obtain ⟨hx1, hgeo⟩ := ma_geok M lab hB R hV h1 hdk
  have hk' : (R.nbr R.k).k = R.k := by rw [ma_nbrk R h]
  have ex : (R.nbr R.k).x = Function.update R.x (R.π ⟨R.k - 1, by omega⟩)
      (R.x (R.π ⟨R.k - 1, by omega⟩) - 1) := by rw [ma_nbrk R h]
  have eπ : (R.nbr R.k).π = R.π * (Fin.cycleRange ⟨R.k - 1, by omega⟩)⁻¹ := by rw [ma_nbrk R h]
  have hdoor := ((ma_isDoor_iff lab R R.k).1 hdk).2
  refine ⟨by rw [hk']; exact hV.1, fun i hi => ?_, fun t ht => ?_, fun c hc => ?_⟩
  · rw [hk'] at hi
    have hne : i ≠ R.π ⟨R.k - 1, by omega⟩ := by
      intro e; have := (ma_pi_lt hf ⟨R.k - 1, by omega⟩).1 (by simp; omega); rw [← e] at this; omega
    refine ⟨by rw [ex, Function.update_of_ne hne]; exact (hfix i hi).1, ?_⟩
    rw [eπ, Perm.mul_apply, Perm.inv_def]
    have : (Fin.cycleRange ⟨R.k - 1, by omega⟩).symm i = i := Fin.ext (by rw [ma_crs_val]; dsimp only; split_ifs <;> omega)
    rw [this]; exact (hfix i hi).2
  · rw [hk'] at ht
    rcases Nat.eq_zero_or_pos t with ht0 | ht0
    · subst ht0; exact hgeo
    · have := ma_vert_nbrk R h (t-1) (by omega) hx1
      rw [show t - 1 + 1 = t by omega] at this
      rw [this]; exact hΔ _ (by omega)
  · rw [hk'] at hc
    obtain ⟨t, ht, htk, htc⟩ := hdoor c hc
    rw [ma_mem_labels]
    refine ⟨t + 1, by rw [hk']; omega, ?_⟩
    rw [ma_vert_nbrk R h t (by omega) hx1]; exact htc

theorem ma_valid_nbrm (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab) (j : ℕ) (hj0 : 1 ≤ j)
    (hj : j < R.k) (hd : R.IsDoor lab j = true) : (R.nbr j).Valid M lab := by
  have h : 1 ≤ R.k ∧ R.k ≤ d := ⟨by omega, hV.1⟩
  have hfix := hV.2.1
  have hΔ := hV.2.2.1
  have hk' : (R.nbr j).k = R.k := by rw [ma_nbrm R h j hj0 hj]
  have ex : (R.nbr j).x = R.x := by rw [ma_nbrm R h j hj0 hj]
  have eπ : (R.nbr j).π = R.π * Equiv.swap ⟨j - 1, by omega⟩ ⟨j, by omega⟩ := by rw [ma_nbrm R h j hj0 hj]
  have hdoor := ((ma_isDoor_iff lab R j).1 hd).2
  refine ⟨by rw [hk']; exact hV.1, fun i hi => ?_, fun t ht => ?_, fun c hc => ?_⟩
  · rw [hk'] at hi
    refine ⟨by rw [ex]; exact (hfix i hi).1, ?_⟩
    rw [eπ, Perm.mul_apply, swap_apply_of_ne_of_ne (ma_fin_ne _ _ (by simp; omega))
      (ma_fin_ne _ _ (by simp; omega))]
    exact (hfix i hi).2
  · rw [hk'] at ht
    by_cases htj : t = j
    · subst htj; exact ma_geom M lab hB R hV t hj0 hj hd
    · rw [ma_vert_nbrm R h j hj0 hj t htj]; exact hΔ _ ht
  · rw [hk'] at hc
    obtain ⟨t, ht, htj, htc⟩ := hdoor c hc
    rw [ma_mem_labels]
    refine ⟨t, by rw [hk']; omega, ?_⟩
    rw [ma_vert_nbrm R h j hj0 hj t htj]; exact htc

theorem ma_down_vert (R : Room d) (t : ℕ) : (ma_down R).vert t = (R.nbr 0).vert t := rfl

theorem ma_valid_down (R : Room d) (hV : R.Valid M lab) (h1 : 1 ≤ R.k)
    (hd0 : R.IsDoor lab 0 = true)
    (hπ0 : R.π ⟨0, by have := hV.1; omega⟩ = ⟨R.k - 1, by have := hV.1; omega⟩)
    (hx : R.x ⟨R.k - 1, by have := hV.1; omega⟩ + 1 = M) :
    (ma_down R).Valid M lab ∧ ∀ c < R.k, c ∈ (ma_down R).labels lab := by
  have h : 1 ≤ R.k ∧ R.k ≤ d := ⟨h1, hV.1⟩
  have hfix := hV.2.1
  have hΔ := hV.2.2.1
  have hk' : (ma_down R).k = R.k - 1 := rfl
  have ex : (ma_down R).x = Function.update R.x (R.π ⟨0, by omega⟩) (R.x (R.π ⟨0, by omega⟩) + 1) := by
    show (R.nbr 0).x = _; rw [ma_nbr0 R h]
  have eπ : (ma_down R).π = R.π * Fin.cycleRange ⟨R.k - 1, by omega⟩ := by
    show (R.nbr 0).π = _; rw [ma_nbr0 R h]
  have hdoor := ((ma_isDoor_iff lab R 0).1 hd0).2
  have hlab : ∀ c < R.k, c ∈ (ma_down R).labels lab := by
    intro c hc
    obtain ⟨t, ht, ht0, htc⟩ := hdoor c hc
    rw [ma_mem_labels]
    refine ⟨t - 1, by rw [hk']; omega, ?_⟩
    rw [ma_down_vert, ma_vert_nbr0 R h (t-1) (by omega), show t - 1 + 1 = t by omega]; exact htc
  refine ⟨⟨by rw [hk']; omega, fun i hi => ?_, fun t ht => ?_, fun c hc => hlab c (by omega)⟩, hlab⟩
  · rw [hk'] at hi
    by_cases hik : i.val = R.k - 1
    · have hi' : i = ⟨R.k - 1, by omega⟩ := Fin.ext hik
      rw [hi']
      refine ⟨by rw [ex, ← hπ0, Function.update_self, hπ0]; exact hx, ?_⟩
      rw [eπ, Perm.mul_apply, ma_cr_self]; exact hπ0
    · have hi2 : R.k ≤ i.val := by omega
      have hne : i ≠ R.π ⟨0, by omega⟩ := by rw [hπ0]; exact ma_fin_ne _ _ (by simp; omega)
      refine ⟨by rw [ex, Function.update_of_ne hne]; exact (hfix i hi2).1, ?_⟩
      rw [eπ, Perm.mul_apply]
      have : Fin.cycleRange ⟨R.k - 1, by omega⟩ i = i := Fin.ext (by rw [ma_cr_val]; dsimp only; split_ifs <;> omega)
      rw [this]; exact (hfix i hi2).2
  · rw [hk'] at ht
    rw [ma_down_vert, ma_vert_nbr0 R h t (by omega)]; exact hΔ _ (by omega)

theorem ma_valid_up (hM : 1 ≤ M) (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab)
    (hk : R.k < d) (hkl : R.k ∈ R.labels lab) :
    (R.up M).Valid M lab ∧
      ∀ c < R.k + 1, ∃ t ≤ R.k + 1, t ≠ 0 ∧ lab ((R.up M).vert t) = c := by
  have hfix := hV.2.1
  have hΔ := hV.2.2.1
  have hfk := hfix ⟨R.k, hk⟩ le_rfl
  have hk' : (R.up M).k = R.k + 1 := by rw [ma_up M R hk]
  have ex : (R.up M).x = Function.update R.x ⟨R.k, hk⟩ (M - 1) := by rw [ma_up M R hk]
  have eπ : (R.up M).π = R.π * (Fin.cycleRange ⟨R.k, hk⟩)⁻¹ := by rw [ma_up M R hk]
  have hcov : ∀ c < R.k + 1, ∃ t ≤ R.k + 1, t ≠ 0 ∧ lab ((R.up M).vert t) = c := by
    intro c hc
    have hc' : c ∈ R.labels lab := by
      rcases Nat.lt_or_ge c R.k with h | h
      · exact hV.2.2.2 c h
      · rw [show c = R.k by omega]; exact hkl
    obtain ⟨t, ht, htc⟩ := (ma_mem_labels lab R c).1 hc'
    exact ⟨t + 1, by omega, by omega, by rw [ma_vert_up M R hk hfk.2 hfk.1 hM t ht]; exact htc⟩
  refine ⟨⟨by rw [hk']; omega, fun i hi => ?_, fun t ht => ?_, fun c hc => ?_⟩, hcov⟩
  · rw [hk'] at hi
    have hne : i ≠ ⟨R.k, hk⟩ := ma_fin_ne _ _ (by simp; omega)
    refine ⟨by rw [ex, Function.update_of_ne hne]; exact (hfix i (by omega)).1, ?_⟩
    rw [eπ, Perm.mul_apply, Perm.inv_def]
    have : (Fin.cycleRange ⟨R.k, hk⟩).symm i = i := Fin.ext (by rw [ma_crs_val]; dsimp only; split_ifs <;> omega)
    rw [this]; exact (hfix i (by omega)).2
  · rw [hk'] at ht
    rcases Nat.eq_zero_or_pos t with ht0 | ht0
    · subst ht0
      rw [ma_vert_up_zero M R hk]
      have hx0 : (fun i => R.vert 0 i) = R.x := by funext i; simp [Room.vert]
      have hu := ma_inDelta_update_pred M (R.vert 0) (hΔ 0 (Nat.zero_le _)) ⟨R.k, hk⟩ ?_
      · have e2 : R.vert 0 = R.x := hx0
        rw [e2, hfk.1] at hu; exact hu
      · intro hk1
        have hk1' : 1 ≤ R.k := hk1
        show R.vert 0 ⟨R.k - 1, by omega⟩ + 1 ≤ _
        -- label k is present: piece k is nonempty at its vertex
        obtain ⟨t, ht, htc⟩ := (ma_mem_labels lab R R.k).1 hkl
        have hy := hΔ t ht
        have hyk : R.vert t ⟨R.k, hk⟩ = M := ma_vert_high M R hfix _ le_rfl t ht
        have h0 : R.vert 0 ⟨R.k, hk⟩ = M := ma_vert_high M R hfix _ le_rfl 0 (Nat.zero_le _)
        have hle := hy.2 ⟨R.k - 1, by omega⟩
        have hmo := ma_vert_mono_t R 0 t (Nat.zero_le _) ⟨R.k - 1, by omega⟩
        rw [h0]
        by_contra hc
        push Not at hc
        apply (hB _ hy).2 R.k (by omega) _ htc
        have ec := ma_cut_succ M (R.vert t) (R.k - 1) (by omega)
        rw [show R.k - 1 + 1 = R.k by omega] at ec
        rw [ec, ma_cut_succ M _ _ hk, hyk]
        omega
    · have := ma_vert_up M R hk hfk.2 hfk.1 hM (t-1) (by omega)
      rw [show t - 1 + 1 = t by omega] at this
      rw [this]; exact hΔ _ (by omega)
  · rw [hk'] at hc
    obtain ⟨t, ht, -, htc⟩ := hcov c hc
    rw [ma_mem_labels]; exact ⟨t, by rw [hk']; exact ht, htc⟩

end val
end ContiguousCake597.Approximate.MEM


namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

theorem ma_isDoor_transfer (lab : (Fin d → ℕ) → ℕ) (R R' : Room d) (j j' : ℕ) (hk : R'.k = R.k)
    (hj' : j' ≤ R'.k) (hf : R'.facetLabels lab j' = R.facetLabels lab j)
    (hd : R.IsDoor lab j = true) : R'.IsDoor lab j' = true := by
  unfold Room.IsDoor at hd ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd ⊢
  exact ⟨hj', by rw [hf, hk]; exact hd.2⟩

section conn
variable (M : ℕ) (lab : (Fin d → ℕ) → ℕ)

theorem ma_conn_up (hM : 1 ≤ M) (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab)
    (hk : R.k < d) (hkl : R.k ∈ R.labels lab) :
    (R.up M).Valid M lab ∧ (R.par lab (R.jstar lab), some R) ∈ (R.up M).conns M lab := by
  obtain ⟨hV', hcov⟩ := ma_valid_up M lab hM hB R hV hk hkl
  obtain ⟨hjs, hl⟩ := ma_jstar_spec lab R hkl
  have hfk := hV.2.1 ⟨R.k, hk⟩ le_rfl
  have hk' : (R.up M).k = R.k + 1 := by rw [ma_up M R hk]
  have ex : (R.up M).x = Function.update R.x ⟨R.k, hk⟩ (M - 1) := by rw [ma_up M R hk]
  have door0 : (R.up M).IsDoor lab 0 = true := by
    rw [ma_isDoor_iff]
    refine ⟨Nat.zero_le _, fun c hc => ?_⟩
    rw [hk'] at hc ⊢
    exact hcov c hc
  have hpar := ma_par_up M lab R hk hfk.2 hfk.1 hM (R.jstar lab) hjs hl
    (fun t ht => ma_label_le M lab hB R hV t ht)
    (ma_door_not_mem lab R _ (ma_caseA_door lab R hV.2.2.2 _ hjs hl))
  have e0 : (R.up M).π ⟨0, by omega⟩ = ⟨R.k, hk⟩ := by
    rw [ma_up M R hk, Perm.mul_apply, Perm.inv_def, ma_crs_zero, hfk.2]
  have h' : 1 ≤ (R.up M).k ∧ (R.up M).k ≤ d := by rw [hk']; omega
  have eK : (⟨(R.up M).k - 1, by omega⟩ : Fin d) = ⟨R.k, hk⟩ := Fin.ext (by simp [hk'])
  have hπ0 : (R.up M).π ⟨0, by omega⟩ = ⟨(R.up M).k - 1, by omega⟩ := by rw [e0, eK]
  have hx : (R.up M).x ⟨(R.up M).k - 1, by omega⟩ + 1 = M := by
    rw [eK, ex, Function.update_self]; omega
  have ht := ma_target_down M (R.up M) h' hπ0 hx
  rw [ma_down_up M R hk hfk.2 hfk.1 hM] at ht
  refine ⟨hV', (ma_mem_conns M lab _ _).2 (Or.inl ⟨0, door0, ?_⟩)⟩
  rw [ht, hpar]

theorem ma_conn_door (hM : 1 ≤ M) (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab)
    (h1 : 1 ≤ R.k) (j : ℕ) (hd : R.IsDoor lab j = true) :
    ∃ R', R.target M j = some R' ∧ R'.Valid M lab ∧ (1 - R.par lab j, some R) ∈ R'.conns M lab := by
  have h : 1 ≤ R.k ∧ R.k ≤ d := ⟨h1, hV.1⟩
  have hjk := ((ma_isDoor_iff lab R j).1 hd).1
  by_cases hdown : j = 0 ∧ R.π ⟨0, by omega⟩ = ⟨R.k - 1, by omega⟩ ∧ R.x ⟨R.k - 1, by omega⟩ + 1 = M
  · obtain ⟨rfl, hπ0, hx⟩ := hdown
    refine ⟨ma_down R, ma_target_down M R h hπ0 hx, ?_⟩
    obtain ⟨hV', hlab'⟩ := ma_valid_down M lab R hV h1 hd hπ0 hx
    set R' := ma_down R with hR'
    have hk' : R'.k = R.k - 1 := rfl
    have hkd : R'.k < d := by omega
    have hkl : R'.k ∈ R'.labels lab := hlab' _ (by omega)
    refine ⟨hV', ?_⟩
    obtain ⟨hjs, hl⟩ := ma_jstar_spec lab R' hkl
    have hfk := hV'.2.1 ⟨R'.k, hkd⟩ le_rfl
    have hpar := ma_par_up M lab R' hkd hfk.2 hfk.1 hM (R'.jstar lab) hjs hl
      (fun t ht => ma_label_le M lab hB R' hV' t ht)
      (ma_door_not_mem lab R' _ (ma_caseA_door lab R' hV'.2.2.2 _ hjs hl))
    have hud : R'.up M = R := ma_up_down M R h hπ0 hx
    rw [hud] at hpar
    rw [ma_mem_conns]
    right
    refine ⟨hkd, hkl, ?_⟩
    rw [hud, hpar]
  · rw [ma_target_nbr M R h j hdown]
    refine ⟨R.nbr j, rfl, ?_⟩
    by_cases hj0 : j = 0
    · subst hj0
      have hnd : ¬ (R.π ⟨0, by omega⟩ = ⟨R.k - 1, by omega⟩ ∧ R.x ⟨R.k - 1, by omega⟩ + 1 = M) :=
        fun hh => hdown ⟨rfl, hh⟩
      have hV' := ma_valid_nbr0 M lab hB R hV h1 hd hnd
      have hk' : (R.nbr 0).k = R.k := by rw [ma_nbr0 R h]
      refine ⟨hV', ?_⟩
      have hd' : (R.nbr 0).IsDoor lab R.k = true :=
        ma_isDoor_transfer lab R _ 0 R.k hk' (by omega) (ma_facet_nbr0 lab R h) hd
      have hpar := ma_par_nbr0 lab R h
      have hpl := ma_par_lt lab (R.nbr 0) R.k
      have hpl2 := ma_par_lt lab R 0
      have h' : 1 ≤ (R.nbr 0).k ∧ (R.nbr 0).k ≤ d := by rw [hk']; exact h
      have ht := ma_target_nbr M (R.nbr 0) h' R.k (fun hh => by omega)
      rw [ma_nbr0_nbrk R h] at ht
      rw [ma_mem_conns]
      left
      refine ⟨R.k, hd', ?_⟩
      rw [ht]; congr 1; omega
    · by_cases hjk' : j = R.k
      · subst hjk'
        obtain ⟨hx1, -⟩ := ma_geok M lab hB R hV h1 hd
        have hV' := ma_valid_nbrk M lab hB R hV h1 hd
        have hk' : (R.nbr R.k).k = R.k := by rw [ma_nbrk R h]
        have h' : 1 ≤ (R.nbr R.k).k ∧ (R.nbr R.k).k ≤ d := by rw [hk']; exact h
        have hback : (R.nbr R.k).nbr 0 = R := ma_nbrk_nbr0 R h hx1
        have hf := ma_facet_nbr0 lab (R.nbr R.k) h'
        rw [hback, hk'] at hf
        refine ⟨hV', ?_⟩
        have hd' : (R.nbr R.k).IsDoor lab 0 = true :=
          ma_isDoor_transfer lab R _ R.k 0 hk' (Nat.zero_le _) hf.symm hd
        have hpar := ma_par_nbr0 lab (R.nbr R.k) h'
        rw [hback, hk'] at hpar
        have hpl := ma_par_lt lab (R.nbr R.k) 0
        have hpl2 := ma_par_lt lab R R.k
        have hnd : ¬ (0 = 0 ∧ (R.nbr R.k).π ⟨0, by omega⟩ = ⟨(R.nbr R.k).k - 1, by omega⟩ ∧
            (R.nbr R.k).x ⟨(R.nbr R.k).k - 1, by omega⟩ + 1 = M) := by
          rintro ⟨-, hπ, hxx⟩
          have hlast := congrFun (ma_vert_nbr0_last (R.nbr R.k) h') ((R.nbr R.k).π ⟨0, by omega⟩)
          rw [Function.update_self, hback, ma_vert_pi] at hlast
          have hle := (hV.2.2.1 R.k le_rfl).2 ((R.nbr R.k).π ⟨0, by omega⟩)
          try rw [hk'] at hlast
          have hval : (0 : ℕ) < R.k := by omega
          simp only [Fin.val_mk, hval, if_true] at hlast
          rw [hπ] at hlast hle
          have eK : (⟨(R.nbr R.k).k - 1, by omega⟩ : Fin d) = ⟨R.k - 1, by omega⟩ := Fin.ext (by simp [hk'])
          rw [eK] at hxx hlast hle
          omega
        have ht := ma_target_nbr M (R.nbr R.k) h' 0 hnd
        rw [hback] at ht
        rw [ma_mem_conns]
        left
        refine ⟨0, hd', ?_⟩
        rw [ht]; congr 1; omega
      · have hj1 : 1 ≤ j := by omega
        have hjl : j < R.k := by omega
        have hV' := ma_valid_nbrm M lab hB R hV j hj1 hjl hd
        have hk' : (R.nbr j).k = R.k := by rw [ma_nbrm R h j hj1 hjl]
        have h' : 1 ≤ (R.nbr j).k ∧ (R.nbr j).k ≤ d := by rw [hk']; exact h
        refine ⟨hV', ?_⟩
        have hd' : (R.nbr j).IsDoor lab j = true :=
          ma_isDoor_transfer lab R _ j j hk' (by omega) (ma_facet_nbrm lab R h j hj1 hjl) hd
        have hpar := ma_par_nbrm lab R h j hj1 hjl
        have hpl := ma_par_lt lab (R.nbr j) j
        have hpl2 := ma_par_lt lab R j
        have ht := ma_target_nbr M (R.nbr j) h' j (fun hh => by omega)
        rw [ma_nbrm_nbrm R h j hj1 hjl] at ht
        rw [ma_mem_conns]
        left
        refine ⟨j, hd', ?_⟩
        rw [ht]; congr 1; omega

end conn
end ContiguousCake597.Approximate.MEM


namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

section key
variable (M : ℕ) (lab : (Fin d → ℕ) → ℕ)

theorem ma_KB (hM : 1 ≤ M) (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab) (p : ℕ)
    (R' : Room d) (hc : (p, some R') ∈ R.conns M lab) :
    R'.Valid M lab ∧ (1 - p, some R) ∈ R'.conns M lab := by
  rcases (ma_mem_conns M lab R _).1 hc with ⟨j, hd, he⟩ | ⟨hk, hkl, he⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨hp, ht⟩ := he
    by_cases h0 : R.k = 0
    · rw [ma_target_zero M R h0] at ht; exact absurd ht (by simp)
    · obtain ⟨R'', ht', hV'', hc''⟩ := ma_conn_door M lab hM hB R hV (by omega) j hd
      have e := Option.some.inj (ht.trans ht')
      subst e
      rw [hp]; exact ⟨hV'', hc''⟩
  · simp only [Prod.mk.injEq, Option.some.injEq] at he
    obtain ⟨hp, rfl⟩ := he
    obtain ⟨hV', hc'⟩ := ma_conn_up M lab hM hB R hV hk hkl
    refine ⟨hV', ?_⟩
    have := ma_par_lt lab R (R.jstar lab)
    rw [hp, show 1 - (1 - R.par lab (R.jstar lab)) = R.par lab (R.jstar lab) by omega]; exact hc'

theorem ma_KU (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab) :
    ∀ c ∈ R.conns M lab, ∀ c' ∈ R.conns M lab, c.1 = c'.1 → c = c' := by
  have hle := ma_label_le M lab hB R hV
  by_cases hkl : R.k ∈ R.labels lab
  · obtain ⟨hjs, hl⟩ := ma_jstar_spec lab R hkl
    have huniq := ma_caseA_unique lab R _ hjs hl
    have hpl := ma_par_lt lab R (R.jstar lab)
    intro c hc c' hc' he
    rcases (ma_mem_conns M lab R _).1 hc with ⟨j, hd, rfl⟩ | ⟨_, _, rfl⟩ <;>
      rcases (ma_mem_conns M lab R _).1 hc' with ⟨j', hd', rfl⟩ | ⟨_, _, rfl⟩
    · rw [huniq j hd, huniq j' hd']
    · exfalso; simp only at he; rw [huniq j hd] at he; omega
    · exfalso; simp only at he; rw [huniq j' hd'] at he; omega
    · rfl
  · obtain ⟨a, b, hab, hb, heq, hda, hdb, hall, hn⟩ := ma_caseB lab R hV.2.2.2 hle hkl
    have hpd := ma_par_dup lab R a b hab hb heq hn
    have hpa := ma_par_lt lab R a
    have hpb := ma_par_lt lab R b
    intro c hc c' hc' he
    rcases (ma_mem_conns M lab R _).1 hc with ⟨j, hd, rfl⟩ | ⟨_, h, _⟩
    · rcases (ma_mem_conns M lab R _).1 hc' with ⟨j', hd', rfl⟩ | ⟨_, h, _⟩
      · simp only at he
        by_cases hjj : j = j'
        · rw [hjj]
        · exfalso
          rcases hall j hd with rfl | rfl <;> rcases hall j' hd' with rfl | rfl <;> omega
      · exact absurd h hkl
    · exact absurd h hkl

theorem ma_KC (hM : 1 ≤ M) (hB : Boundary M lab) (R : Room d) (hV : R.Valid M lab)
    (hnc : ¬ R.Complete M lab) :
    (∃ R', (1, some R') ∈ R.conns M lab) ∧ ((∃ R', (0, some R') ∈ R.conns M lab) ∨ R = R0 d M) := by
  have hle := ma_label_le M lab hB R hV
  by_cases hkl : R.k ∈ R.labels lab
  · obtain ⟨hjs, hl⟩ := ma_jstar_spec lab R hkl
    have hdj := ma_caseA_door lab R hV.2.2.2 _ hjs hl
    have hkd : R.k < d := by
      by_contra hc
      apply hnc
      refine ⟨hV, by have := hV.1; omega, fun c hc => ?_⟩
      rcases Nat.lt_or_ge c R.k with h | h
      · exact hV.2.2.2 c h
      · rw [show c = R.k by have := hV.1; omega]; exact hkl
    have hup : (1 - R.par lab (R.jstar lab), some (R.up M)) ∈ R.conns M lab :=
      (ma_mem_conns M lab R _).2 (Or.inr ⟨hkd, hkl, rfl⟩)
    have hdoor : (R.par lab (R.jstar lab), R.target M (R.jstar lab)) ∈ R.conns M lab :=
      (ma_mem_conns M lab R _).2 (Or.inl ⟨_, hdj, rfl⟩)
    have hpl := ma_par_lt lab R (R.jstar lab)
    by_cases h0 : R.k = 0
    · have hR0 := ma_valid_k0 M lab R hV h0
      have hj0 : R.jstar lab = 0 := by omega
      rw [hj0] at hup
      have hp0 : R.par lab 0 = 0 := by rw [hR0]; exact ma_par_R0 M lab
      rw [hp0] at hup
      exact ⟨⟨_, hup⟩, Or.inr hR0⟩
    · have hts := ma_target_some M R ⟨by omega, hV.1⟩ (R.jstar lab)
      obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.1 hts
      rw [hT] at hdoor
      rcases Nat.lt_or_ge (R.par lab (R.jstar lab)) 1 with hp | hp
      · rw [show R.par lab (R.jstar lab) = 0 by omega] at hdoor hup
        exact ⟨⟨_, hup⟩, Or.inl ⟨_, hdoor⟩⟩
      · rw [show R.par lab (R.jstar lab) = 1 by omega] at hdoor hup
        exact ⟨⟨_, hdoor⟩, Or.inl ⟨_, hup⟩⟩
  · obtain ⟨a, b, hab, hb, heq, hda, hdb, hall, hn⟩ := ma_caseB lab R hV.2.2.2 hle hkl
    have hpd := ma_par_dup lab R a b hab hb heq hn
    have hpa := ma_par_lt lab R a
    have hpb := ma_par_lt lab R b
    have h' : 1 ≤ R.k ∧ R.k ≤ d := ⟨by omega, hV.1⟩
    obtain ⟨Ta, hTa⟩ := Option.ne_none_iff_exists'.1 (ma_target_some M R h' a)
    obtain ⟨Tb, hTb⟩ := Option.ne_none_iff_exists'.1 (ma_target_some M R h' b)
    have ha : (R.par lab a, some Ta) ∈ R.conns M lab :=
      (ma_mem_conns M lab R _).2 (Or.inl ⟨a, hda, by rw [hTa]⟩)
    have hb' : (R.par lab b, some Tb) ∈ R.conns M lab :=
      (ma_mem_conns M lab R _).2 (Or.inl ⟨b, hdb, by rw [hTb]⟩)
    rcases Nat.lt_or_ge (R.par lab a) 1 with hp | hp
    · rw [show R.par lab a = 0 by omega] at ha
      rw [show R.par lab b = 1 by omega] at hb'
      exact ⟨⟨_, hb'⟩, Or.inl ⟨_, ha⟩⟩
    · rw [show R.par lab a = 1 by omega] at ha
      rw [show R.par lab b = 0 by omega] at hb'
      exact ⟨⟨_, ha⟩, Or.inl ⟨_, hb'⟩⟩

end key

section MA
variable (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (hM : 1 ≤ M) (hB : Boundary M lab)
include hM hB

theorem R0_valid : (R0 d M).Valid M lab ∧ (R0 d M).pred M lab = none := by
  refine ⟨ma_R0_valid M lab, ?_⟩
  have hV := ma_R0_valid (d := d) M lab
  have hd0 : (R0 d M).IsDoor lab 0 = true := by
    rw [ma_isDoor_iff]; exact ⟨le_rfl, fun c hc => absurd hc (by simp [R0])⟩
  have hmem : ((0 : ℕ), (none : Option (Room d))) ∈ (R0 d M).conns M lab :=
    (ma_mem_conns M lab _ _).2 (Or.inl ⟨0, hd0, by rw [ma_par_R0, ma_target_zero M _ rfl]⟩)
  unfold Room.pred
  rw [ma_find_unique _ 0 _ (fun c hc hc1 => ma_KU M lab hB _ hV c hc _ hmem hc1) hmem rfl]
  rfl

theorem succ_valid (R R' : Room d) (hR : R.Valid M lab) (h : R.succ M lab = some R') :
    R'.Valid M lab ∧ R'.pred M lab = some R := by
  unfold Room.succ at h
  cases hf : (R.conns M lab).find? (fun c => decide (c.1 = 1)) with
  | none => rw [hf] at h; simp at h
  | some c =>
    rw [hf] at h
    have hc := List.mem_of_find?_eq_some hf
    have hc1 := List.find?_some hf
    obtain ⟨c1, c2⟩ := c
    simp only [decide_eq_true_eq] at hc1
    simp only [Option.bind_some] at h
    subst hc1 h
    obtain ⟨hV', hback⟩ := ma_KB M lab hM hB R hR 1 R' hc
    refine ⟨hV', ?_⟩
    unfold Room.pred
    rw [ma_find_unique _ 0 _ (fun c hc hc1 => ma_KU M lab hB R' hV' c hc _ hback hc1) hback rfl]
    rfl

theorem pred_valid (R R' : Room d) (hR : R.Valid M lab) (h : R.pred M lab = some R') :
    R'.Valid M lab ∧ R'.succ M lab = some R := by
  unfold Room.pred at h
  cases hf : (R.conns M lab).find? (fun c => decide (c.1 = 0)) with
  | none => rw [hf] at h; simp at h
  | some c =>
    rw [hf] at h
    have hc := List.mem_of_find?_eq_some hf
    have hc1 := List.find?_some hf
    obtain ⟨c1, c2⟩ := c
    simp only [decide_eq_true_eq] at hc1
    simp only [Option.bind_some] at h
    subst hc1 h
    obtain ⟨hV', hback⟩ := ma_KB M lab hM hB R hR 0 R' hc
    refine ⟨hV', ?_⟩
    unfold Room.succ
    rw [ma_find_unique _ 1 _ (fun c hc hc1 => ma_KU M lab hB R' hV' c hc _ hback hc1) hback rfl]
    rfl

theorem succ_none (R : Room d) (hR : R.Valid M lab) (h : R.succ M lab = none) :
    R.Complete M lab := by
  by_contra hnc
  obtain ⟨⟨T, hT⟩, -⟩ := ma_KC M lab hM hB R hR hnc
  unfold Room.succ at h
  rw [ma_find_unique _ 1 _ (fun c hc hc1 => ma_KU M lab hB R hR c hc _ hT hc1) hT rfl] at h
  simp at h

theorem pred_none (R : Room d) (hR : R.Valid M lab) (h : R.pred M lab = none) :
    R = R0 d M ∨ R.Complete M lab := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, h0⟩ := ma_KC M lab hM hB R hR hcon.2
  rcases h0 with ⟨T, hT⟩ | hR0
  · unfold Room.pred at h
    rw [ma_find_unique _ 0 _ (fun c hc hc1 => ma_KU M lab hB R hR c hc _ hT hc1) hT rfl] at h
    simp at h
  · exact hcon.1 hR0

end MA
end ContiguousCake597.Approximate.MEM

open ContiguousCake597.Approximate.MEM in
theorem solution {d : ℕ} (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (hM : 1 ≤ M)
    (hB : Boundary M lab) :
    ((R0 d M).Valid M lab ∧ (R0 d M).pred M lab = none) ∧
    (∀ R R' : Room d, R.Valid M lab → R.succ M lab = some R' →
      R'.Valid M lab ∧ R'.pred M lab = some R) ∧
    (∀ R R' : Room d, R.Valid M lab → R.pred M lab = some R' →
      R'.Valid M lab ∧ R'.succ M lab = some R) ∧
    (∀ R : Room d, R.Valid M lab → R.succ M lab = none → R.Complete M lab) ∧
    (∀ R : Room d, R.Valid M lab → R.pred M lab = none → R = R0 d M ∨ R.Complete M lab) :=
  ⟨R0_valid M lab hM hB, fun R R' => succ_valid M lab hM hB R R', fun R R' => pred_valid M lab hM hB R R',
   fun R => succ_none M lab hM hB R, fun R => pred_none M lab hM hB R⟩
