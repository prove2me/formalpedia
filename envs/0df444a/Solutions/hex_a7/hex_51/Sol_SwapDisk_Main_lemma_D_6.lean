-- Prove2me | solution 1 for SwapDisk.Main.lemma_D_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T23:14:55.823276+00:00
-- url     : https://prove2.me/submissions/4ec8dbe9-b23d-436b-8938-0608828de405

import Mathlib
import Definitions.hex_e3.hex_dd.Def_SwapDisk_Main_Geometry

namespace SwapDiskSol

/-- `D T = Σ_k C(T,k) |T − 2k|`. -/
def D (T : ℕ) : ℤ := ∑ k ∈ Finset.range (T + 1), (T.choose k : ℤ) * |(T : ℤ) - 2 * k|

lemma abs_pm (x : ℤ) : |x - 1| + |x + 1| = 2 * |x| + 2 * (if x = 0 then 1 else 0) := by
  split_ifs with h
  · subst h; norm_num
  · rcases lt_or_gt_of_ne h with h | h
    · rw [abs_of_neg (by omega), abs_of_nonpos (by omega), abs_of_neg h]; ring
    · rw [abs_of_nonneg (by omega), abs_of_pos (by omega), abs_of_pos h]; ring

lemma pascal_sum (T : ℕ) (a : ℕ → ℤ) :
    ∑ k ∈ Finset.range (T + 2), ((T + 1).choose k : ℤ) * a k =
      ∑ k ∈ Finset.range (T + 1), (T.choose k : ℤ) * (a k + a (k + 1)) := by
  rw [Finset.sum_range_succ' _ (T + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_range_succ (fun k => (T.choose (k + 1) : ℤ) * a (k + 1)) T,
    Finset.sum_range_succ' (fun k => (T.choose k : ℤ) * a k) T]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right]
  ring

lemma D_succ (T : ℕ) :
    D (T + 1) = 2 * D T + 2 * (if Even T then (T.choose (T / 2) : ℤ) else 0) := by
  have h1 : D (T + 1) = ∑ k ∈ Finset.range (T + 1),
      (T.choose k : ℤ) * (|(T : ℤ) - 2 * k - 1| + |(T : ℤ) - 2 * k + 1|) := by
    unfold D
    rw [show T + 1 + 1 = T + 2 by rfl]
    have := pascal_sum T (fun k => |(T : ℤ) - 2 * k + 1|)
    rw [show ∑ k ∈ Finset.range (T + 2), ((T + 1).choose k : ℤ) * |((T + 1 : ℕ) : ℤ) - 2 * k|
        = ∑ k ∈ Finset.range (T + 2), ((T + 1).choose k : ℤ) * |(T : ℤ) - 2 * k + 1| from
      Finset.sum_congr rfl fun k _ => by congr 2; push_cast; ring, this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_comm (|(T : ℤ) - 2 * k - 1|)]; congr 3; push_cast; ring
  rw [h1]
  simp_rw [abs_pm, mul_add, Finset.sum_add_distrib]
  unfold D
  rw [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_; ring
  · rcases Nat.even_or_odd T with ⟨m, hm⟩ | hodd
    · rw [if_pos ⟨m, hm⟩, Finset.sum_eq_single m]
      · have : T / 2 = m := by omega
        rw [this, if_pos (by subst hm; push_cast; ring)]; ring
      · intro b _ hb
        rw [if_neg (by subst hm; push_cast; omega)]; ring
      · intro h; simp at h; omega
    · rw [if_neg (Nat.not_even_iff_odd.2 hodd)]
      refine Finset.sum_eq_zero fun k _ => ?_
      obtain ⟨m, hm⟩ := hodd
      rw [if_neg (by subst hm; push_cast; omega)]; ring

lemma D_zero : D 0 = 0 := by simp [D]

lemma hA (m : ℕ) : ((2 * m + 2 : ℕ) : ℤ) * ((2 * m + 1).choose m : ℤ) =
    2 * (2 * m + 1) * ((2 * m).choose m : ℤ) := by
  have h := Nat.add_one_mul_choose_eq (2 * m) m
  have h2 := Nat.choose_symm_half m
  rw [h2] at h
  have h' : ((2 * m + 1 : ℕ) : ℤ) * ((2 * m).choose m : ℤ) = ((2 * m + 1).choose m : ℤ) * (m + 1) := by
    exact_mod_cast h
  push_cast at h' ⊢; linear_combination (-2) * h'

lemma hB (m : ℕ) : ((2 * m + 2 : ℕ) : ℤ) * ((2 * m + 1).choose m : ℤ) =
    ((2 * m + 2).choose (m + 1) : ℤ) * (m + 1) := by
  have h := Nat.add_one_mul_choose_eq (2 * m + 1) m
  exact_mod_cast h

lemma D_odd (m : ℕ) : D (2 * m + 1) = 2 * (2 * m + 1) * ((2 * m).choose m : ℤ) := by
  induction m with
  | zero => rw [D_succ, D_zero]; simp
  | succ m ih =>
    have e1 : D (2 * m + 2) = 2 * D (2 * m + 1) := by
      rw [D_succ, if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩)]; ring
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, D_succ, e1, ih,
      if_pos ⟨m + 1, by ring⟩, show (2 * m + 2) / 2 = m + 1 by omega,
      show 2 * (m + 1) = 2 * m + 2 by ring]
    have := hA m; have := hB m
    push_cast at *
    nlinarith

lemma D_even (m : ℕ) : D (2 * m + 2) = 2 * (2 * m + 2) * ((2 * m + 1).choose m : ℤ) := by
  rw [D_succ, if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩), D_odd]
  have := hA m; push_cast at *; linarith

lemma D_closed (S : ℕ) : D (S + 1) = 2 * (S + 1) * (S.choose (S / 2) : ℤ) := by
  rcases Nat.even_or_odd' S with ⟨m, rfl | rfl⟩
  · rw [D_odd, show 2 * m / 2 = m by omega]; push_cast; ring
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, D_even, show (2 * m + 1) / 2 = m by omega]
    push_cast; ring

lemma cb (n : ℕ) : 16 ^ n * (n + 1) ≤ (2 * n + 1) ^ 2 * ((2 * n).choose n) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at key
    set c := (2 * n).choose n
    set c' := (2 * (n + 1)).choose (n + 1)
    refine Nat.le_of_mul_le_mul_right (c := (n + 1) ^ 2) ?_ (by positivity)
    have e : (2 * (n + 1) + 1) ^ 2 * c' ^ 2 * (n + 1) ^ 2 = (2 * n + 3) ^ 2 * (4 * ((2 * n + 1) ^ 2 * c ^ 2)) := by
      have : (n + 1) * c' = 2 * (2 * n + 1) * c := key
      calc (2 * (n + 1) + 1) ^ 2 * c' ^ 2 * (n + 1) ^ 2 = (2 * n + 3) ^ 2 * ((n + 1) * c') ^ 2 := by ring
        _ = _ := by rw [this]; ring
    rw [e]
    calc 16 ^ (n + 1) * (n + 1 + 1) * (n + 1) ^ 2 = 16 ^ n * (n + 1) * (16 * (n + 2) * (n + 1)) := by ring
      _ ≤ (2 * n + 1) ^ 2 * c ^ 2 * (16 * (n + 2) * (n + 1)) := Nat.mul_le_mul_right _ ih
      _ ≤ (2 * n + 1) ^ 2 * c ^ 2 * (4 * (2 * n + 3) ^ 2) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = _ := by ring

lemma key_ineq (S : ℕ) : 4 ^ S ≤ 2 * (S + 1) * (S.choose (S / 2)) ^ 2 := by
  rcases Nat.even_or_odd' S with ⟨m, rfl | rfl⟩
  · rw [show 2 * m / 2 = m by omega, pow_mul]
    have h := cb m
    set c := (2 * m).choose m
    norm_num
    refine Nat.le_of_mul_le_mul_right (c := 2 * m + 1) ?_ (by omega)
    nlinarith
  · rw [show (2 * m + 1) / 2 = m by omega, pow_succ, pow_mul]
    have h := cb m
    have hA' : (2 * m + 2) * (2 * m + 1).choose m = 2 * (2 * m + 1) * (2 * m).choose m := by
      have := hA m; exact_mod_cast this
    set c := (2 * m).choose m
    set c' := (2 * m + 1).choose m
    norm_num
    refine Nat.le_of_mul_le_mul_right (c := 2 * m + 2) ?_ (by omega)
    have : 2 * (2 * m + 1 + 1) * c' ^ 2 * (2 * m + 2) = 2 * ((2 * m + 2) * c') ^ 2 := by ring
    rw [this, hA']
    nlinarith

lemma regroup (T : ℕ) :
    ∑ ε : Fin T → Bool, |∑ i, (if ε i then (1 : ℝ) else -1) * 1| = (D T : ℝ) := by
  have hs : ∀ ε : Fin T → Bool, ∑ i, (if ε i then (1 : ℝ) else -1) * 1 =
      2 * ((Finset.univ.filter (fun i => ε i = true)).card : ℝ) - T := by
    intro ε
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin T => ε i = true)
    simp only [mul_one, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have : ((Finset.univ.filter (fun i : Fin T => ¬ ε i = true)).card : ℝ) =
        T - (Finset.univ.filter (fun i : Fin T => ε i = true)).card := by
      have hc' : (_ : ℝ) = _ := congrArg (Nat.cast (R := ℝ)) hc; push_cast at hc'; linarith
    simp only [Bool.not_eq_true] at this ⊢
    rw [this]; ring
  let e : (Fin T → Bool) ≃ Finset (Fin T) :=
    { toFun := fun ε => Finset.univ.filter (fun i => ε i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := by intro ε; funext i; simp
      right_inv := by intro s; ext i; simp }
  rw [Fintype.sum_equiv e _ (fun s => |2 * (s.card : ℝ) - T|) (fun ε => by rw [hs]; rfl)]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (f := fun k : ℕ => |2 * (k : ℝ) - T|), Finset.card_univ, Fintype.card_fin]
  unfold D
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul, abs_sub_comm]

lemma mT_eq (S : ℕ) : SwapDisk.Main.mT (S + 1) = ((S + 1 : ℕ) : ℝ) * (S.choose (S / 2) : ℝ) / 2 ^ S := by
  unfold SwapDisk.Main.mT KhintchineTwoRegime.K
  rw [regroup, D_closed]
  push_cast
  field_simp
  ring

end SwapDiskSol

open SwapDiskSol in
theorem solution :
    (∀ T : ℕ, 1 ≤ T →
      SwapDisk.Main.mT T = (T : ℝ) * ((T - 1).choose ((T - 1) / 2) : ℝ) / (2 : ℝ) ^ (T - 1) ∧
      Real.sqrt ((T : ℝ) / 2) ≤ SwapDisk.Main.mT T) ∧
    SwapDisk.Main.mT 2 = Real.sqrt ((2 : ℝ) / 2) := by
  refine ⟨fun T hT => ?_, ?_⟩
  · obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
    rw [Nat.add_sub_cancel, mT_eq]
    refine ⟨rfl, ?_⟩
    rw [Real.sqrt_le_iff]
    have hk : ((4 ^ S : ℕ) : ℝ) ≤ ((2 * (S + 1) * (S.choose (S / 2)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast key_ineq S
    push_cast at hk ⊢
    refine ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul, show (2 : ℝ) ^ (S * 2) = 4 ^ S by
      rw [pow_mul']; norm_num]
    nlinarith [show (0 : ℝ) ≤ S by positivity]
  · rw [show (2 : ℕ) = 1 + 1 from rfl, mT_eq]
    norm_num
