-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:46:40.900496+00:00
-- url     : https://prove2.me/submissions/f9d9a671-a715-46cc-a661-25dc9c5cadd6

import Mathlib
import Definitions.hex_28.hex_7d.Def_SingleSampleCombPI_XOS_Supplement_Scalar

open scoped ENNReal

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

open Filter

private lemma gridPoint {M k : ℕ} (hm : 0 < M) (hk : k ≤ M) :
    (k : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (0 : ℝ) < M := by exact_mod_cast hm
  exact ⟨by positivity, (div_le_one h).mpr (by exact_mod_cast hk)⟩

private lemma removeUnit {v : Scalar} (hv : ScalarValid v) {k M : ℕ}
    (hk : 0 < k) (h : k ≤ M) :
    v ((k : ℝ) / M) - v (((k - 1 : ℕ) : ℝ) / M) ≤ v ((k : ℝ) / M) / k := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := hv.2.2.2.2 (gridPoint (hk.trans_le h) h) (Set.left_mem_Icc.mpr zero_le_one)
    (show 0 ≤ 1 - 1 / (k : ℝ) by rw [sub_nonneg]; exact (div_le_one hp).mpr h1)
    (show 0 ≤ 1 / (k : ℝ) by positivity) (by ring)
  simp only [smul_eq_mul, hv.1, mul_zero, add_zero] at hc
  rw [Nat.cast_sub hk, Nat.cast_one]
  rw [show (1 - 1 / (k : ℝ)) * (k / (M : ℝ)) = (k - 1 : ℝ) / M by field_simp] at hc
  linarith only [hc, show 1 / (k : ℝ) * v (k / (M : ℝ)) = v (k / (M : ℝ)) / k by ring]

private lemma trimGrid {n M : ℕ} (hm : 0 < M) (r : Fin n → Scalar)
    (hr : ∀ i, ScalarValid (r i)) (G : ℝ) (hg : 0 ≤ G)
    (bound : ∀ k : Fin n → Fin (M+1), (∑ i, (k i).val) ≤ M →
      (∑ i, r i ((k i).val / (M : ℝ))) ≤ G)
    (d : ℕ) (k : Fin n → ℕ) (hk : ∀ i, k i ≤ M) (hs : ∑ i, k i ≤ M + d) :
    (M : ℝ) * (∑ i, r i (k i / (M : ℝ))) ≤ ((M : ℝ) + d) * G := by
  induction d generalizing k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (bound (fun i => ⟨k i, Nat.lt_succ_of_le (hk i)⟩) hs)
      (Nat.cast_nonneg M)
  | succ d ih =>
    rw [Nat.cast_succ]
    by_cases small : ∑ i, k i ≤ M+d
    · linarith [ih k hk small]
    have total : ∑ i, k i = M + d + 1 := by omega
    have total' : ∑ i, (k i : ℝ) = (M : ℝ) + d + 1 := by exact_mod_cast total
    let T := ∑ j, r j (k j / (M : ℝ))
    let S := (M : ℝ) + d + 1
    obtain ⟨i, hi, loss⟩ : ∃ i, 0 < k i ∧ S *
        (r i (k i / (M : ℝ)) - r i (((k i - 1 : ℕ) : ℝ) / M)) ≤ T := by
      by_contra! hc
      have lt (i : Fin n) (hi : 0 < k i) : (k i : ℝ) * T < S * r i (k i / (M : ℝ)) := by
        have hh := (hc i hi).trans_le (mul_le_mul_of_nonneg_left (removeUnit (hr i) hi (hk i))
          (show 0 ≤ S by unfold S; positivity))
        rw [← mul_div_assoc, lt_div_iff₀ (by positivity : (0:ℝ) < k i), mul_comm T] at hh
        exact hh
      have somePos : ∃ i, 0 < k i := by
        by_contra! he
        simp [fun i => Nat.eq_zero_of_le_zero (he i)] at total
      obtain ⟨i, hi⟩ := somePos
      have hsum := Finset.sum_lt_sum (s := Finset.univ) (f := fun j => (k j : ℝ) * T)
        (g := fun j => S * r j (k j / (M : ℝ))) (fun j _ => by
          rcases Nat.eq_zero_or_pos (k j) with h|h
          · simp [h, (hr j).1]
          · exact (lt j h).le) ⟨i, Finset.mem_univ _, lt i hi⟩
      rw [← Finset.sum_mul, ← Finset.mul_sum, total'] at hsum
      exact (lt_irrefl (S * T)) hsum
    let l := Function.update k i (k i - 1)
    have hl (j : Fin n) : l j ≤ M := by
      by_cases h : j = i
      · subst j; simpa [l] using (Nat.sub_le (k i) 1).trans (hk i)
      · simpa [l, h] using hk j
    have eq (j : Fin n) (hj : j ∈ Finset.univ.erase i) : l j = k j :=
      Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    have sl : ∑ j, l j ≤ M+d := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_congr rfl eq]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at total
      simp only [l, Function.update_self]
      change (∑ x ∈ Finset.univ.erase i, k x) + (k i - 1) ≤ M + d
      omega
    have h := ih l hl sl
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        Finset.sum_congr rfl (show ∀ j ∈ Finset.univ.erase i,
          r j (l j / (M : ℝ)) = r j (k j / (M : ℝ)) from fun j hj => by rw [eq j hj]),
        show l i = k i - 1 by simp [l]] at h
    have h' : (M : ℝ) * (T - (r i (k i / (M : ℝ)) - r i (((k i - 1 : ℕ) : ℝ) / M))) ≤
        ((M : ℝ) + d) * G := by
      unfold T
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      linarith only [h]
    change (M : ℝ) * T ≤ _
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < M + d by positivity)
    have hs' : 0 ≤ S := by unfold S; positivity
    have hprod := mul_le_mul_of_nonneg_left h' hs'
    have hloss := mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg M)
    unfold S at hprod hloss
    linarith only [hprod, hloss]

theorem solution {n : ℕ} (r : Fin n → Scalar) (hr : ∀ i, ScalarValid (r i)) :
    (∀ M : ℕ, 1 ≤ M → (M:ℝ)/(M+n) * scalarOpt r ≤ scalarGridOpt M r) ∧
    Filter.Tendsto (fun M : ℕ => scalarGridOpt M r) Filter.atTop (nhds (scalarOpt r)) := by
  have bounded : BddAbove {z | ∃ x, scalarFeasible x ∧ z = ∑ i, r i (x i)} := by
    refine ⟨∑ i, r i 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_le_sum fun i _ => (hr i).2.2.1 (hx.1 i)
      (Set.right_mem_Icc.mpr zero_le_one) (hx.1 i).2
  have feasible (M : ℕ) (hm : 1 ≤ M) (k : Fin n → Fin (M+1)) (hk : ∑ i, (k i).val ≤ M) :
      scalarFeasible (fun i => (k i).val / (M:ℝ)) := by
    refine ⟨fun i => gridPoint hm (Nat.le_of_lt_succ (k i).isLt), ?_⟩
    rw [← Finset.sum_div, div_le_one (by positivity : (0:ℝ) < M)]
    exact_mod_cast hk
  have sandwich (M : ℕ) (hm : 1 ≤ M) : (M:ℝ)/(M+n) * scalarOpt r ≤ scalarGridOpt M r ∧
      scalarGridOpt M r ≤ scalarOpt r := by
    let W := {z | ∃ k : Fin n → Fin (M+1), (∑ i, (k i).val) ≤ M ∧
      z = ∑ i, r i ((k i).val / (M:ℝ))}
    have incl : W ⊆ {z | ∃ x, scalarFeasible x ∧ z = ∑ i, r i (x i)} := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, feasible M hm k hk, rfl⟩
    have zero : 0 ∈ W := ⟨fun _ => 0, by simp, by simp [fun i => (hr i).1]⟩
    have gb := bounded.mono incl
    have gn : 0 ≤ scalarGridOpt M r := le_csSup gb zero
    refine ⟨?_, csSup_le_csSup bounded ⟨0, zero⟩ incl⟩
    have pm : (0:ℝ) < M := by positivity
    have pd : (0:ℝ) < M + n := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ pd, mul_comm (scalarGridOpt M r), ← le_div_iff₀' pm]
    apply csSup_le ⟨0, incl zero⟩
    rintro _ ⟨x, hx, rfl⟩
    let k := fun i => ⌈x i * (M:ℝ)⌉₊
    have hk (i) : k i ≤ M := Nat.ceil_le.mpr (mul_le_of_le_one_left pm.le (hx.1 i).2)
    have hs : ∑ i, k i ≤ M+n := by
      have hsum : ∑ i, (k i : ℝ) ≤ (M:ℝ)+n := calc
        _ ≤ ∑ i, (x i * (M:ℝ) + 1) := Finset.sum_le_sum fun i _ =>
          (Nat.ceil_lt_add_one (mul_nonneg (hx.1 i).1 pm.le)).le
        _ ≤ _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact add_le_add_left (mul_le_of_le_one_left pm.le hx.2) _
      exact_mod_cast hsum
    rw [le_div_iff₀' pm]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun i => r i (k i / (M:ℝ)))
      (fun i _ => (hr i).2.2.1 (hx.1 i) (gridPoint hm (hk i))
        ((le_div_iff₀ pm).mpr (Nat.le_ceil _)))) pm.le) ?_
    exact trimGrid hm r hr _ gn (fun l hl => le_csSup gb ⟨l, hl, rfl⟩) n k hk hs
  refine ⟨fun M hm => (sandwich M hm).1, ?_⟩
  have htop : Tendsto (fun M : ℕ => (M:ℝ)+n) atTop atTop :=
    tendsto_atTop_mono (fun M => le_add_of_nonneg_right (Nat.cast_nonneg n)) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun M : ℕ => (M:ℝ)/(M+n)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (n:ℝ))).div_atTop htop)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with M hM
    field_simp
    <;> ring
  have lim := hlim.mul_const (scalarOpt r)
  rw [one_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun M hM => (sandwich M hM).1)
    ((eventually_ge_atTop 1).mono fun M hM => (sandwich M hM).2)
