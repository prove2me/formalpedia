-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.appendix_A_claim
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:14:51.131092+00:00
-- url     : https://prove2.me/submissions/1436a80b-6482-4d64-a163-a5301ad1bdd2

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets
import Theorems.hex_3f.hex_2a.Thm_TarskiQuasiFPT_UpperBound_Recursion_theorem_5_tree
import Theorems.hex_1b.hex_e1.Thm_TarskiQuasiFPT_UpperBound_Recursion_base_one

set_option autoImplicit false

open QAlgorithms

namespace TQFApp

noncomputable def EE (r : ℕ) : ℕ := (⌈Real.logb 2 (((r : ℝ) + 3) / 3)⌉).toNat

theorem EE_le_iff (r j : ℕ) : EE r ≤ j ↔ r + 3 ≤ 3 * 2 ^ j := by
  unfold EE
  rw [Int.toNat_le, Int.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  rw [show (((j : ℤ) : ℝ)) = ((j : ℕ) : ℝ) by norm_cast, Real.rpow_natCast,
    div_le_iff₀ (by norm_num)]
  constructor
  · intro h
    have : ((r + 3 : ℕ) : ℝ) ≤ ((3 * 2 ^ j : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((r + 3 : ℕ) : ℝ) ≤ ((3 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith

theorem EE_spec (r : ℕ) : r + 3 ≤ 3 * 2 ^ (EE r) := (EE_le_iff r _).1 le_rfl

theorem EE_mono {a b : ℕ} (h : a ≤ b) : EE a ≤ EE b :=
  (EE_le_iff a _).2 (by have := EE_spec b; omega)

theorem one_le_EE {r : ℕ} (hr : 1 ≤ r) : 1 ≤ EE r := by
  by_contra h
  have h0 : EE r ≤ 0 := by omega
  rw [EE_le_iff] at h0
  simp at h0; omega

theorem EE_one : EE 1 = 1 := le_antisymm ((EE_le_iff 1 1).2 (by norm_num)) (one_le_EE le_rfl)

theorem EE_half {k : ℕ} (hk : 2 ≤ k) : 1 + EE (k / 2 - 1) ≤ EE k := by
  have h1 := one_le_EE (show 1 ≤ k by omega)
  have hs := EE_spec k
  obtain ⟨e, he⟩ : ∃ e, EE k = e + 1 := ⟨EE k - 1, by omega⟩
  rw [he] at hs ⊢
  have : EE (k / 2 - 1) ≤ e := by
    rw [EE_le_iff]; rw [pow_succ] at hs; omega
  omega

/-- the coefficient recursion -/
def cc : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | (k + 2) => cc (k + 1) + 1 + 2 ^ (k + 4) * (k + 2) * (cc ((k + 2) / 2 - 1) + 1)
decreasing_by all_goals omega

theorem cc_succ_succ (k : ℕ) :
    cc (k + 2) = cc (k + 1) + 1 + 2 ^ (k + 4) * (k + 2) * (cc ((k + 2) / 2 - 1) + 1) := by
  rw [cc]

theorem key_ineq_j (j : ℕ) (hj : 20 ≤ j) : 8 * (2 * j + 1) * 4 ^ j + 1 ≤ 4 * 5 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ, pow_succ]
    have h4 : 4 * (2 * (j + 1) + 1) ≤ 5 * (2 * j + 1) := by omega
    have : 8 * (2 * (j + 1) + 1) * (4 ^ j * 4) ≤ 5 * (8 * (2 * j + 1) * 4 ^ j) := by
      calc 8 * (2 * (j + 1) + 1) * (4 ^ j * 4) = 8 * 4 ^ j * (4 * (2 * (j + 1) + 1)) := by ring
        _ ≤ 8 * 4 ^ j * (5 * (2 * j + 1)) := Nat.mul_le_mul_left _ h4
        _ = 5 * (8 * (2 * j + 1) * 4 ^ j) := by ring
    omega

theorem key_ineq (k : ℕ) (hk : 40 ≤ k) :
    1 + 2 ^ (k + 2) * k * 5 ^ (k / 2 - 1) ≤ 4 * 5 ^ (k - 1) := by
  set j := k / 2 with hjdef
  have hj : 20 ≤ j := by omega
  have hkj : k ≤ 2 * j + 1 := by omega
  have hkj' : 2 * j ≤ k := by omega
  have hq := key_ineq_j j hj
  have e1 : 2 ^ (k + 2) * k ≤ 8 * (2 * j + 1) * 4 ^ j := by
    calc 2 ^ (k + 2) * k ≤ 2 ^ (2 * j + 1 + 2) * (2 * j + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hkj
      _ = 8 * (2 * j + 1) * 4 ^ j := by
          rw [show 2 * j + 1 + 2 = 3 + 2 * j by ring, pow_add, pow_mul]; norm_num; ring
  have e2 : 5 ^ (j - 1) * 5 ^ j = 5 ^ (2 * j - 1) := by
    rw [← pow_add]; congr 1; omega
  have e3 : 5 ^ (2 * j - 1) ≤ 5 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : 1 ≤ 5 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
  calc 1 + 2 ^ (k + 2) * k * 5 ^ (j - 1)
      ≤ 5 ^ (j - 1) + 8 * (2 * j + 1) * 4 ^ j * 5 ^ (j - 1) := by
        have := Nat.mul_le_mul_right (5 ^ (j - 1)) e1; omega
    _ = (8 * (2 * j + 1) * 4 ^ j + 1) * 5 ^ (j - 1) := by ring
    _ ≤ (4 * 5 ^ j) * 5 ^ (j - 1) := Nat.mul_le_mul_right _ hq
    _ = 4 * 5 ^ (2 * j - 1) := by rw [← e2]; ring
    _ ≤ 4 * 5 ^ (k - 1) := Nat.mul_le_mul_left _ e3

theorem cc_bound : ∃ D : ℕ, 1 ≤ D ∧ ∀ k, cc k + 1 ≤ D * 5 ^ k := by
  refine ⟨((Finset.range 40).sup fun k => cc k + 1) + 1, by omega, ?_⟩
  set D := ((Finset.range 40).sup fun k => cc k + 1) + 1 with hD
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 40
    · have h1 : cc k + 1 ≤ (Finset.range 40).sup fun k => cc k + 1 :=
        Finset.le_sup (f := fun k => cc k + 1) (Finset.mem_range.2 hk)
      have : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by norm_num)
      calc cc k + 1 ≤ D := by omega
        _ = D * 1 := by ring
        _ ≤ D * 5 ^ k := Nat.mul_le_mul_left _ this
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      rw [cc_succ_succ]
      have i1 := ih (k' + 1) (by omega)
      have i2 := ih ((k' + 2) / 2 - 1) (by omega)
      have key := key_ineq (k' + 2) (by omega)
      have hsub : k' + 2 - 1 = k' + 1 := by omega
      rw [hsub] at key
      set a := 2 ^ (k' + 4) * (k' + 2) with ha
      set m := (k' + 2) / 2 - 1 with hm
      have step : a * (cc m + 1) ≤ a * (D * 5 ^ m) := Nat.mul_le_mul_left _ i2
      have hD1 : 1 ≤ D := by omega
      have k2 : D * (1 + a * 5 ^ m) ≤ D * (4 * 5 ^ (k' + 1)) := Nat.mul_le_mul_left _ key
      have e1 : D * (1 + a * 5 ^ m) = D + a * (D * 5 ^ m) := by ring
      have e2 : D * (4 * 5 ^ (k' + 1)) = 4 * (D * 5 ^ (k' + 1)) := by ring
      have e3 : D * 5 ^ (k' + 2) = 5 * (D * 5 ^ (k' + 1)) := by ring
      rw [e3]; rw [e1, e2] at k2
      omega

end TQFApp

namespace TQFApp
open TarskiQuasiFPT.UpperBound

theorem log_facts {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Real.logb 2 n ∧ ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 n := by
  have h1 : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simp; exact_mod_cast hn
  refine ⟨h1, ?_⟩
  have h2 : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  push_cast; linarith

theorem tree_bound {n : ℕ} (hn : 2 ≤ n) : ∀ r : ℕ, 1 ≤ r →
    ∃ T : DecisionTree (Point n r) (Point n r × Label) (Point n r),
      ∀ g : Point n r → Point n r × Label, IsSafe g →
        IsSolution g (T.eval g) ∧
        (T.queries g : ℝ) ≤ (cc r : ℝ) * Real.logb 2 n ^ (EE r) := by
  obtain ⟨hl1, hL⟩ := log_facts hn
  set l := Real.logb 2 n with hl
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    rcases Nat.lt_or_ge r 2 with h | h
    · obtain rfl : r = 1 := by omega
      obtain ⟨U, hU⟩ := Recursion.base_one (n := n) (by omega)
      refine ⟨U, fun g hg => ⟨(hU g hg.1).1, ?_⟩⟩
      have hq : ((U.queries g : ℕ) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (hU g hg.1).2
      rw [EE_one, show cc 1 = 2 by rw [cc]]
      push_cast; linarith
    · obtain ⟨k', rfl⟩ : ∃ k', r = k' + 2 := ⟨r - 2, by omega⟩
      set m := (k' + 2) / 2 - 1 with hm
      set x1 : ℝ := (cc (k' + 2 - 1) : ℝ) * l ^ (EE (k' + 2 - 1)) with hx1
      set x2 : ℝ := (cc m : ℝ) * l ^ (EE m) with hx2
      have hx1n : 0 ≤ x1 := by positivity
      have hx2n : 0 ≤ x2 := by positivity
      obtain ⟨T, hT⟩ := Recursion.theorem_5_tree (n := n) (k := k' + 2) (by omega) (by omega)
        (⌊x1⌋₊) (⌊x2⌋₊)
        (by
          obtain ⟨U, hU⟩ := ih (k' + 2 - 1) (by omega) (by omega)
          exact ⟨U, fun g hg => ⟨(hU g hg).1, Nat.le_floor (hU g hg).2⟩⟩)
        (by
          intro hm1
          obtain ⟨U, hU⟩ := ih m (by omega) hm1
          exact ⟨U, fun g hg => ⟨(hU g hg).1, Nat.le_floor (hU g hg).2⟩⟩)
      refine ⟨T, fun g hg => ⟨(hT g hg).1, ?_⟩⟩
      have hq := (hT g hg).2
      have hq' : ((T.queries g : ℕ) : ℝ) ≤ ((⌊x1⌋₊ + 1 + 2 ^ (k' + 2) * (2 * (k' + 2) *
          (Nat.log 2 n + 1)) * (⌊x2⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hq
      have f1 : (⌊x1⌋₊ : ℝ) ≤ x1 := Nat.floor_le hx1n
      have f2 : (⌊x2⌋₊ : ℝ) ≤ x2 := Nat.floor_le hx2n
      have hsub : k' + 2 - 1 = k' + 1 := by omega
      set P := l ^ (EE (k' + 2)) with hP
      have p1 : l ^ (EE (k' + 2 - 1)) ≤ P := pow_le_pow_right₀ hl1 (EE_mono (by omega))
      have p0 : 1 ≤ P := one_le_pow₀ hl1
      have hhalf : 1 + EE m ≤ EE (k' + 2) := EE_half (by omega)
      have p2 : l * l ^ (EE m) ≤ P := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hl1 (by omega)
      have p3 : l ≤ P := by
        calc l = l ^ 1 := (pow_one l).symm
          _ ≤ P := pow_le_pow_right₀ hl1 (by omega)
      have hcc : (cc (k' + 2) : ℝ) = (cc (k' + 2 - 1) : ℝ) + 1 +
          (2 : ℝ) ^ (k' + 2 + 2) * ((k' + 2 : ℕ) : ℝ) * ((cc m : ℝ) + 1) := by
        rw [cc_succ_succ, hsub, ← hm]; push_cast; ring
      rw [hcc]
      push_cast at hq'
      have hLl : (Nat.log 2 n : ℝ) + 1 ≤ 2 * l := by exact_mod_cast hL
      have c1n : (0 : ℝ) ≤ cc (k' + 2 - 1) := by positivity
      have cmn : (0 : ℝ) ≤ cc m := by positivity
      have hk0 : (0 : ℝ) ≤ (2 : ℝ) ^ (k' + 2) * (2 * ((k' : ℝ) + 2)) := by positivity
      -- bound the big term
      have big : (2 : ℝ) ^ (k' + 2) * (2 * ((k' : ℝ) + 2) * ((Nat.log 2 n : ℝ) + 1)) *
          ((⌊x2⌋₊ : ℝ) + 1) ≤ (2 : ℝ) ^ (k' + 2 + 2) * ((k' : ℝ) + 2) * ((cc m : ℝ) * P + P) := by
        have s1 : ((⌊x2⌋₊ : ℝ) + 1) ≤ x2 + 1 := by linarith
        have s0 : (0 : ℝ) ≤ (⌊x2⌋₊ : ℝ) + 1 := by positivity
        have s2 : (2 * l) * (x2 + 1) ≤ 2 * ((cc m : ℝ) * P + P) := by
          have : l * x2 ≤ (cc m : ℝ) * P := by
            rw [hx2]
            calc l * ((cc m : ℝ) * l ^ (EE m)) = (cc m : ℝ) * (l * l ^ (EE m)) := by ring
              _ ≤ (cc m : ℝ) * P := mul_le_mul_of_nonneg_left p2 cmn
          nlinarith
        calc (2 : ℝ) ^ (k' + 2) * (2 * ((k' : ℝ) + 2) * ((Nat.log 2 n : ℝ) + 1)) *
              ((⌊x2⌋₊ : ℝ) + 1)
            = ((2 : ℝ) ^ (k' + 2) * (2 * ((k' : ℝ) + 2))) * (((Nat.log 2 n : ℝ) + 1) *
              ((⌊x2⌋₊ : ℝ) + 1)) := by ring
          _ ≤ ((2 : ℝ) ^ (k' + 2) * (2 * ((k' : ℝ) + 2))) * ((2 * l) * (x2 + 1)) := by
              apply mul_le_mul_of_nonneg_left _ hk0
              exact mul_le_mul hLl s1 s0 (by linarith)
          _ ≤ ((2 : ℝ) ^ (k' + 2) * (2 * ((k' : ℝ) + 2))) * (2 * ((cc m : ℝ) * P + P)) :=
              mul_le_mul_of_nonneg_left s2 hk0
          _ = (2 : ℝ) ^ (k' + 2 + 2) * ((k' : ℝ) + 2) * ((cc m : ℝ) * P + P) := by ring
      have t1 : x1 ≤ (cc (k' + 2 - 1) : ℝ) * P := by
        rw [hx1]; exact mul_le_mul_of_nonneg_left p1 c1n
      have : (T.queries g : ℝ) ≤ (cc (k' + 2 - 1) : ℝ) * P + P +
          (2 : ℝ) ^ (k' + 2 + 2) * ((k' : ℝ) + 2) * ((cc m : ℝ) * P + P) := by linarith
      have e : ((k' + 2 : ℕ) : ℝ) = (k' : ℝ) + 2 := by push_cast; ring
      rw [e]
      calc (T.queries g : ℝ) ≤ _ := this
        _ = _ := by ring

end TQFApp

open TarskiQuasiFPT.UpperBound in
theorem solution :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      ∃ T : DecisionTree (Point n r) (Point n r × Label) (Point n r),
        ∀ f : Point n r → Point n r × Label, IsSafe f →
          IsSolution f (T.eval f) ∧
          (T.queries f : ℝ) ≤
            A * 5 ^ r * Real.logb 2 n ^ (⌈Real.logb 2 (((r : ℝ) + 3) / 3)⌉).toNat := by
  obtain ⟨D, hD1, hD⟩ := TQFApp.cc_bound
  refine ⟨(D : ℝ), by exact_mod_cast hD1, ?_⟩
  intro n r hn hr
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    refine ⟨DecisionTree.leaf (fun _ => 0), fun f _ => ⟨?_, ?_⟩⟩
    · simp only [DecisionTree.eval]
      rcases h2 : (f (fun _ => 0)).2 with _ | _
      · exact Or.inr ⟨le_of_eq (Subsingleton.elim _ _), h2⟩
      · exact Or.inl ⟨le_of_eq (Subsingleton.elim _ _), h2⟩
    · simp only [DecisionTree.queries, Nat.cast_zero, Nat.cast_one, Real.logb_one]
      positivity
  · obtain ⟨T, hT⟩ := TQFApp.tree_bound h r hr
    refine ⟨T, fun f hf => ⟨(hT f hf).1, ?_⟩⟩
    have h1 := (hT f hf).2
    have hl : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    have hc : ((TQFApp.cc r : ℕ) : ℝ) + 1 ≤ (D : ℝ) * 5 ^ r := by exact_mod_cast hD r
    have hp : 0 ≤ Real.logb 2 n ^ (TQFApp.EE r) := pow_nonneg hl _
    calc (T.queries f : ℝ) ≤ (TQFApp.cc r : ℝ) * Real.logb 2 n ^ (TQFApp.EE r) := h1
      _ ≤ (D : ℝ) * 5 ^ r * Real.logb 2 n ^ (TQFApp.EE r) :=
          mul_le_mul_of_nonneg_right (by linarith) hp
      _ = _ := rfl
