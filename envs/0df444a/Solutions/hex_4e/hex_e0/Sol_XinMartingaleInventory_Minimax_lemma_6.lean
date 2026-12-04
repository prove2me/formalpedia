-- Prove2me | solution 1 for XinMartingaleInventory.Minimax.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:55:04.710169+00:00
-- url     : https://prove2.me/submissions/d4ad750e-7501-47ed-b66e-32b1dbf46c81

import Definitions.hex_0e.hex_8e.Def_XinMartingaleInventory_Minimax_constructions
import Definitions.hex_55.hex_1a.Def_XinMartingaleInventory_Minimax_continuation

open Set Filter Topology

namespace XinL6
open XinMartingaleInventory.Minimax

theorem A_step (U b : ℚ) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : -1 ≤ j) (h2 : j ≤ N) :
    A U b (N+1) j = A U b (N+1) (j+1) * ((j+1)/(b+(j+1))) := by
  have hpos : (0:ℚ) < b + (j+1) := by
    have : (0:ℚ) ≤ (j:ℚ)+1 := by exact_mod_cast (by omega : (0:ℤ) ≤ j+1)
    linarith
  rcases eq_or_lt_of_le h2 with h | h
  · subst h
    simp only [A, Nat.cast_add, Nat.cast_one]
    rw [if_neg (by omega), if_pos (by simp)]
    have : Finset.Icc ((N:ℤ)+1) ((N:ℤ)+1-1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.prod_empty]
    push_cast
    have : (0:ℚ) < (N:ℚ)+1 := by positivity
    field_simp
  · simp only [A, Nat.cast_add, Nat.cast_one]
    rw [if_neg (by omega), if_neg (by omega)]
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (show j+1 ≤ (N:ℤ)+1-1 by omega),
      Finset.prod_insert (by simp)]
    push_cast
    ring

theorem A_neg_one (U b : ℚ) (N : ℕ) : A U b (N+1) (-1) = 0 := by
  simp only [A]
  rw [if_neg (by omega)]
  rw [Finset.prod_eq_zero (i := 0) (by simp) (by simp), mul_zero]

theorem A_pos (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : 0 ≤ j) (h2 : j ≤ N+1) :
    0 < A U b (N+1) j := by
  simp only [A]
  split_ifs with h
  · push_cast; positivity
  · refine mul_pos hU (Finset.prod_pos fun k hk => ?_)
    have : (1:ℚ) ≤ k := by exact_mod_cast (by simp at hk; omega : (1:ℤ) ≤ k)
    exact div_pos (by linarith) (by linarith)

theorem A_mono_step (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : -1 ≤ j)
    (h2 : j ≤ N) : A U b (N+1) j ≤ A U b (N+1) (j+1) := by
  rw [A_step U b hb N j h1 h2]
  have hp := A_pos U b hU hb N (j+1) (by omega) (by omega)
  have h0 : (0:ℚ) ≤ (j:ℚ)+1 := by exact_mod_cast (by omega : (0:ℤ) ≤ j+1)
  have : ((j:ℚ)+1)/(b+((j:ℚ)+1)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  nlinarith [div_nonneg h0 (show (0:ℚ) ≤ b+((j:ℚ)+1) by linarith)]

theorem mono_of_step (e : ℤ → ℝ) (lo hi : ℤ) (h : ∀ i, lo ≤ i → i < hi → e i ≤ e (i+1)) :
    ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → e i ≤ e j := by
  intro i j hi' hij hj
  induction j, hij using Int.leInduction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (h k (by omega) (by omega))

theorem exists_step (p : ℕ → Prop) (M : ℕ) (h0 : p 0) (hM : ¬ p M) :
    ∃ i < M, p i ∧ ¬ p (i+1) := by
  induction M with
  | zero => exact absurd h0 hM
  | succ M ih =>
    by_cases h : p M
    · exact ⟨M, by omega, h, hM⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih h
      exact ⟨i, by omega, h1, h2⟩

theorem a_mono (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (i j : ℤ) (h1 : -1 ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ N+1) : (A U b (N+1) i : ℝ) ≤ (A U b (N+1) j : ℝ) :=
  mono_of_step (fun j => (A U b (N+1) j : ℝ)) (-1) (N+1)
    (fun k hk1 hk2 => by exact_mod_cast A_mono_step U b hU hb N k hk1 (by omega)) i j h1 h2 h3

theorem a_pos (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : 0 ≤ j) (h2 : j ≤ N+1) :
    (0:ℝ) < (A U b (N+1) j : ℝ) := by exact_mod_cast A_pos U b hU hb N j h1 h2

theorem A_top (U b : ℚ) (N : ℕ) : A U b (N+1) N = U := by
  simp only [A]
  rw [if_neg (by omega)]
  rw [Finset.Icc_eq_empty (by push_cast; omega), Finset.prod_empty, mul_one]

theorem B_eq (U b : ℚ) (N : ℕ) (j : ℤ) :
    (B U b (N+1) j : ℝ) = (j:ℝ) / ((b:ℝ)+((N:ℝ)+1)) * (A U b (N+1) j : ℝ) := by
  simp only [B]; push_cast; ring

theorem B_step (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : 0 ≤ j) (h2 : j ≤ N) :
    (B U b (N+1) j : ℝ) < (B U b (N+1) (j+1) : ℝ) := by
  rw [B_eq, B_eq]
  have ha := a_mono U b hU hb N j (j+1) (by omega) (by omega) (by omega)
  have hp := a_pos U b hU hb N (j+1) (by omega) (by omega)
  have hj : (0:ℝ) ≤ j := by exact_mod_cast h1
  have hbT : (0:ℝ) < (b:ℝ)+((N:ℝ)+1) := by
    have : (0:ℝ) < b := by exact_mod_cast hb
    positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hbT]
  push_cast
  nlinarith

theorem B_zero (U b : ℚ) (N : ℕ) : (B U b (N+1) 0 : ℝ) = 0 := by simp [B]

theorem B_top (U b : ℚ) (hb : 0 < b) (N : ℕ) : (B U b (N+1) ((N:ℤ)+1) : ℝ) = U := by
  simp only [B, A]
  rw [if_pos (by push_cast; ring)]
  have : (0:ℚ) < (N:ℚ)+1 := by positivity
  push_cast
  field_simp

theorem B_mono (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (i j : ℤ) (h1 : 0 ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ N+1) : (B U b (N+1) i : ℝ) ≤ (B U b (N+1) j : ℝ) :=
  mono_of_step (fun j => (B U b (N+1) j : ℝ)) 0 (N+1)
    (fun k hk1 hk2 => (B_step U b hU hb N k hk1 (by omega)).le) i j h1 h2 h3

theorem gamma_spec (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) : 0 ≤ gamma U b N d ∧ gamma U b N d ≤ N ∧
      d ≤ (A U b (N+1) (gamma U b N d) : ℝ) ∧
      (N ≠ 0 → d ≠ 0 → (A U b (N+1) (gamma U b N d - 1) : ℝ) < d) := by
  by_cases h0 : N = 0 ∨ d = 0
  · have hg : gamma U b N d = 0 := by simp [gamma, h0]
    rw [hg]
    refine ⟨le_rfl, by omega, ?_, fun h1 h2 => absurd h0 (by tauto)⟩
    rcases h0 with h0 | h0
    · subst h0
      have h := A_top U b 0
      simp only [Nat.cast_zero, zero_add] at h
      simpa [h] using hdU
    · rw [h0]; exact (a_pos U b hU hb N 0 le_rfl (by omega)).le
  · push_neg at h0
    have hd : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0.2)
    obtain ⟨i, hi, h1, h2⟩ := exists_step (fun i : ℕ => (A U b (N+1) ((i:ℤ)-1) : ℝ) < d) (N+1)
      (by simpa [A_neg_one] using hd)
      (by simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, A_top, not_lt]; exact hdU)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, not_lt] at h2
    have hg : gamma U b N d = i := by
      simp only [gamma, h0.1, h0.2, or_self, if_false]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
      · rw [if_pos ⟨h1, h2⟩]
      · intro k hk hki
        rw [Finset.mem_range] at hk
        rw [if_neg]
        rintro ⟨hk1, hk2⟩
        rcases lt_or_gt_of_ne hki with hlt | hlt
        · have := a_mono U b hU hb N k ((i:ℤ)-1) (by omega) (by omega) (by omega)
          linarith
        · have := a_mono U b hU hb N i ((k:ℤ)-1) (by omega) (by omega) (by omega)
          linarith
    rw [hg]
    exact ⟨by omega, by omega, h2, fun _ _ => h1⟩

theorem upsilon_spec (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (x : ℝ) (j : ℤ) (hj0 : 0 ≤ j)
    (hjN : j ≤ N) (hxU : x < U) (h1 : (B U b (N+1) j : ℝ) ≤ x) (h2 : x < (B U b (N+1) (j+1) : ℝ)) :
    upsilon U b N x = j := by
  by_cases hN : N = 0
  · subst hN; simp [upsilon]; omega
  simp only [upsilon, hN, if_false, if_neg hxU.ne]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat, by omega⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by omega))]
  · rw [if_pos ⟨h1, h2⟩]
  · intro k hk hki
    rw [Finset.mem_range] at hk
    rw [if_neg]
    rintro ⟨hk1, hk2⟩
    rcases lt_or_gt_of_ne hki with hlt | hlt
    · have := B_mono U b hU hb N ((k:ℤ)+1) i (by omega) (by omega) (by omega)
      linarith
    · have := B_mono U b hU hb N ((i:ℤ)+1) k (by omega) (by omega) (by omega)
      linarith

noncomputable def sg (U b : ℚ) (N : ℕ) (g : ℤ) (d : ℝ) (j : ℤ) : ℝ :=
  if j < g then -(b:ℝ) else ((N:ℝ)+1) - ((b:ℝ)+((N:ℝ)+1)) / (A U b (N+1) j : ℝ) * d

noncomputable def kp (U b : ℚ) (N : ℕ) (g : ℤ) (d : ℝ) (j : ℤ) : ℝ :=
  if j < g then ((b:ℝ)+((N:ℝ)+1)) * (B U b (N+1) g : ℝ) + (((N:ℝ)+1)*b - ((b:ℝ)+1)*g)*d
  else (((N:ℝ)+1) - j) * b * d

noncomputable def cc (U b : ℚ) (N : ℕ) (g : ℤ) (j : ℤ) : ℝ := if j < g then 0 else (B U b (N+1) j : ℝ)

theorem glue (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (g : ℤ) (hg : 0 ≤ g) (d : ℝ) (k : ℤ)
    (hk1 : g - 1 ≤ k) (hk2 : k ≤ N) :
    sg U b N g d k * cc U b N g (k+1) + kp U b N g d k =
      sg U b N g d (k+1) * cc U b N g (k+1) + kp U b N g d (k+1) := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hN : (0:ℝ) ≤ N := by positivity
  by_cases hkg : k < g
  · have hk : k = g - 1 := by omega
    subst hk
    simp only [sg, kp, cc, sub_add_cancel, if_pos hkg, lt_irrefl, if_false]
    have hp := a_pos U b hU hb N g hg (by omega)
    rw [B_eq]
    field_simp
    ring
  · have h1 : ¬ k + 1 < g := by omega
    simp only [sg, kp, cc, if_neg hkg, if_neg h1]
    have hs : (A U b (N+1) k : ℝ) = (A U b (N+1) (k+1) : ℝ) * (((k:ℝ)+1)/((b:ℝ)+((k:ℝ)+1))) := by
      rw [A_step U b hb N k (by omega) hk2]; push_cast; ring
    have hp := a_pos U b hU hb N (k+1) (by omega) (by omega)
    have hk0 : (0:ℝ) ≤ k := by exact_mod_cast (by omega : (0:ℤ) ≤ k)
    rw [hs, B_eq]
    field_simp
    push_cast
    ring

theorem piece_open (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) (j : ℤ) (hj1 : gamma U b N d - 1 ≤ j) (hj2 : j ≤ N) (t : ℝ)
    (ht1 : cc U b N (gamma U b N d) j ≤ t) (ht2 : t < cc U b N (gamma U b N d) (j+1)) :
    explicitG U b (N+1) t d = sg U b N (gamma U b N d) d j * t + kp U b N (gamma U b N d) d j := by
  obtain ⟨hg0, hgN, hga, -⟩ := gamma_spec U b hU hb N d hd0 hdU
  set g := gamma U b N d with hgdef
  have hc1 : cc U b N g (j+1) = (B U b (N+1) (j+1) : ℝ) := by
    simp only [cc]; rw [if_neg (by omega)]
  have htU : t < U := by
    rw [hc1] at ht2
    have := B_mono U b hU hb N (j+1) (N+1) (by omega) (by omega) le_rfl
    rw [B_top U b hb N] at this
    linarith
  simp only [explicitG, add_tsub_cancel_right, if_neg htU.ne, ← hgdef]
  by_cases hjg : j < g
  · have hj : j = g - 1 := by omega
    subst hj
    rw [hc1, sub_add_cancel] at ht2
    rw [if_pos ht2]
    simp only [F, sg, kp, if_pos hjg, sub_add_cancel]
    push_cast
    ring
  · have hgj := B_mono U b hU hb N g j hg0 (by omega) (by omega)
    have ht1' : (B U b (N+1) j : ℝ) ≤ t := by simpa [cc, hjg] using ht1
    rw [if_neg (by linarith)]
    rw [upsilon_spec U b hU hb N t j (by omega) hj2 htU ht1' (hc1 ▸ ht2)]
    simp only [G, sg, kp, if_neg hjg]
    push_cast
    ring

theorem B_nonneg (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : 0 ≤ j) (h2 : j ≤ N+1) :
    (0:ℝ) ≤ (B U b (N+1) j : ℝ) := by
  have := B_mono U b hU hb N 0 j le_rfl h1 h2
  rwa [B_zero] at this

theorem cc_mono (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (g : ℤ) (hg : 0 ≤ g) (i j : ℤ)
    (h1 : g - 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ N+1) : cc U b N g i ≤ cc U b N g j := by
  refine mono_of_step (cc U b N g) (g-1) (N+1) (fun k hk1 hk2 => ?_) i j h1 h2 h3
  by_cases hk : k < g
  · simp only [cc, if_pos hk]
    split_ifs
    · exact le_rfl
    · exact B_nonneg U b hU hb N (k+1) (by omega) (by omega)
  · simp only [cc, if_neg hk, if_neg (show ¬ k + 1 < g by omega)]
    exact (B_step U b hU hb N k (by omega) (by omega)).le

theorem sg_mono (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) (i j : ℤ) (h1 : gamma U b N d - 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ N+1) :
    sg U b N (gamma U b N d) d i ≤ sg U b N (gamma U b N d) d j := by
  obtain ⟨hg0, hgN, hga, -⟩ := gamma_spec U b hU hb N d hd0 hdU
  set g := gamma U b N d
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hbT : (0:ℝ) < (b:ℝ)+((N:ℝ)+1) := by positivity
  refine mono_of_step (sg U b N g d) (g-1) (N+1) (fun k hk1 hk2 => ?_) i j h1 h2 h3
  by_cases hk : k < g
  · have hk' : k + 1 = g := by omega
    simp only [sg, if_pos hk, hk', lt_irrefl, if_false]
    have hp := a_pos U b hU hb N g hg0 (by omega)
    have : ((b:ℝ)+((N:ℝ)+1)) / (A U b (N+1) g : ℝ) * d ≤ (b:ℝ)+((N:ℝ)+1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]; nlinarith
    linarith
  · simp only [sg, if_neg hk, if_neg (show ¬ k + 1 < g by omega)]
    have hp := a_pos U b hU hb N k (by omega) (by omega)
    have hm := a_mono U b hU hb N k (k+1) (by omega) (by omega) (by omega)
    have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hbT.le hp hm) hd0
    linarith

theorem piece (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) (j : ℤ) (hj1 : gamma U b N d - 1 ≤ j) (hj2 : j ≤ N) (t : ℝ)
    (ht : t ∈ Icc (cc U b N (gamma U b N d) j) (cc U b N (gamma U b N d) (j+1))) :
    explicitG U b (N+1) t d = sg U b N (gamma U b N d) d j * t + kp U b N (gamma U b N d) d j := by
  obtain ⟨hg0, hgN, hga, -⟩ := gamma_spec U b hU hb N d hd0 hdU
  rcases ht.2.lt_or_eq with h | h
  · exact piece_open U b hU hb N d hd0 hdU j hj1 hj2 t ht.1 h
  rw [h, glue U b hU hb N _ hg0 d j hj1 hj2]
  have hc1 : cc U b N (gamma U b N d) (j+1) = (B U b (N+1) (j+1) : ℝ) := by
    simp only [cc]; rw [if_neg (by omega)]
  by_cases hjN : j = N
  · subst hjN
    rw [hc1, B_top U b hb N]
    simp only [explicitG, if_pos rfl, G, sg, kp, if_neg (show ¬ (N:ℤ) + 1 < gamma U b N d by omega)]
    push_cast
    ring
  · refine piece_open U b hU hb N d hd0 hdU (j+1) (by omega) (by omega) _ le_rfl ?_
    rw [hc1]
    simp only [cc, if_neg (show ¬ j + 1 + 1 < gamma U b N d by omega)]
    exact B_step U b hU hb N (j+1) (by omega) (by omega)

theorem coverR (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (g : ℤ) (hg0 : 0 ≤ g) (hgN : g ≤ N)
    (x : ℝ) (hx0 : 0 ≤ x) (hxU : x < U) :
    ∃ j, g - 1 ≤ j ∧ j ≤ N ∧ cc U b N g j ≤ x ∧ x < cc U b N g (j+1) := by
  obtain ⟨i, hi, h1, h2⟩ := exists_step (fun i : ℕ => cc U b N g (g-1+i) ≤ x) ((N:ℤ)+2-g).toNat
    (by simp [cc, hx0]) (by
      simp only [not_le]
      rw [show g - 1 + (((N:ℤ)+2-g).toNat : ℤ) = (N:ℤ)+1 by omega]
      simp only [cc, if_neg (show ¬ (N:ℤ)+1 < g by omega), B_top U b hb N, hxU])
  refine ⟨g-1+i, by omega, by omega, h1, ?_⟩
  simpa [add_assoc] using h2

theorem A_rel (U b : ℚ) (hb : 0 < b) (N : ℕ) (j : ℤ) (hj : j ≤ N+1) :
    ((N:ℚ)+1) * A U b (N+1) j = (b+((N:ℚ)+1)) * A U b (N+2) j := by
  have hN : (0:ℚ) < (N:ℚ)+1 := by positivity
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    simp only [A]
    rw [if_pos (by push_cast; ring), if_neg (by push_cast; omega),
      Finset.Icc_eq_empty (by push_cast; omega), Finset.prod_empty]
    push_cast
    field_simp
  · simp only [A]
    rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega)]
    have hI : Finset.Icc (j+1) (((N+2:ℕ):ℤ)-1) = insert ((N:ℤ)+1) (Finset.Icc (j+1) (((N+1:ℕ):ℤ)-1)) := by
      push_cast
      rw [show (N:ℤ)+2-1 = (N:ℤ)+1 by ring, show (N:ℤ)+1-1 = N by ring]
      exact (Finset.insert_Icc_right_eq_Icc_add_one (by omega)).symm
    rw [hI, Finset.prod_insert (by simp)]
    have : (0:ℚ) < b + ((N:ℚ)+1) := by positivity
    push_cast
    field_simp

theorem a_rel (U b : ℚ) (hb : 0 < b) (N : ℕ) (j : ℤ) (hj : j ≤ N+1) :
    (A U b (N+1) j : ℝ) = ((b:ℝ)+((N:ℝ)+1)) / ((N:ℝ)+1) * (A U b (N+2) j : ℝ) := by
  have h := A_rel U b hb N j hj
  have hN : (0:ℝ) < (N:ℝ)+1 := by positivity
  have h' : ((N:ℝ)+1) * (A U b (N+1) j : ℝ) = ((b:ℝ)+((N:ℝ)+1)) * (A U b (N+2) j : ℝ) := by
    exact_mod_cast h
  field_simp
  linarith

theorem g_le_h (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) : gamma U b N d ≤ gamma U b (N+1) d := by
  obtain ⟨hg0, hgN, hga, hgl⟩ := gamma_spec U b hU hb N d hd0 hdU
  obtain ⟨hh0, hhN, hha, -⟩ := gamma_spec U b hU hb (N+1) d hd0 hdU
  by_cases h0 : N = 0 ∨ d = 0
  · have hg : gamma U b N d = 0 := by simp [gamma, h0]
    omega
  push_neg at h0
  by_contra hlt
  push_neg at hlt
  have hl := hgl h0.1 h0.2
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hN : (0:ℝ) < (N:ℝ)+1 := by positivity
  have e := a_rel U b hb N (gamma U b (N+1) d) (by omega)
  have hm := a_mono U b hU hb N (gamma U b (N+1) d) (gamma U b N d - 1) (by omega) (by omega) (by omega)
  have hp := a_pos U b hU hb (N+1) (gamma U b (N+1) d) hh0 (by push_cast at hhN ⊢; omega)
  have : (A U b (N+2) (gamma U b (N+1) d) : ℝ) ≤ (A U b (N+1) (gamma U b (N+1) d) : ℝ) := by
    rw [e, div_mul_eq_mul_div, le_div_iff₀ hN]; nlinarith
  push_cast at hha
  linarith

theorem sg_nonpos (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) (k : ℤ) (hk1 : gamma U b N d - 1 ≤ k) (hk2 : k ≤ N) (hk : k < gamma U b (N+1) d) :
    sg U b N (gamma U b N d) d k ≤ 0 := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  by_cases hkg : k < gamma U b N d
  · simp only [sg, if_pos hkg]; linarith
  obtain ⟨hg0, -, -, -⟩ := gamma_spec U b hU hb N d hd0 hdU
  obtain ⟨hh0, hhN, hha, hhl⟩ := gamma_spec U b hU hb (N+1) d hd0 hdU
  have hd : d ≠ 0 := by
    intro h0
    have : gamma U b (N+1) d = 0 := by simp [gamma, h0]
    omega
  have hl := hhl (by omega) hd
  simp only [sg, if_neg hkg]
  have hN : (0:ℝ) < (N:ℝ)+1 := by positivity
  have hm := a_mono U b hU hb (N+1) k (gamma U b (N+1) d - 1) (by omega) (by omega) (by push_cast; omega)
  push_cast at hm hl
  have hp := a_pos U b hU hb N k (by omega) (by omega)
  have e := a_rel U b hb N k (by omega)
  rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hp, e]
  have : ((b:ℝ)+((N:ℝ)+1)) / ((N:ℝ)+1) * ((N:ℝ)+1) = (b:ℝ)+((N:ℝ)+1) := by field_simp
  nlinarith

theorem sg_nonneg' (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) (k : ℤ) (hk2 : k ≤ N) (hk : gamma U b (N+1) d ≤ k) :
    0 ≤ sg U b N (gamma U b N d) d k := by
  have hgh := g_le_h U b hU hb N d hd0 hdU
  obtain ⟨hh0, hhN, hha, -⟩ := gamma_spec U b hU hb (N+1) d hd0 hdU
  simp only [sg, if_neg (show ¬ k < gamma U b N d by omega)]
  have hN : (0:ℝ) < (N:ℝ)+1 := by positivity
  have hm := a_mono U b hU hb (N+1) (gamma U b (N+1) d) k (by omega) hk (by push_cast; omega)
  push_cast at hm hha
  have hp := a_pos U b hU hb N k (by omega) (by omega)
  have e := a_rel U b hb N k (by omega)
  rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hp, e]
  have : ((b:ℝ)+((N:ℝ)+1)) / ((N:ℝ)+1) * ((N:ℝ)+1) = (b:ℝ)+((N:ℝ)+1) := by field_simp
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hbN : (0:ℝ) ≤ (b:ℝ)+((N:ℝ)+1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (hha.trans hm) hbN]

end XinL6

open XinMartingaleInventory.Minimax XinL6 in
theorem solution (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (T : ℕ) (hT : 1 ≤ T) (d : ℝ) (hd : d ∈ Set.Icc 0 (U : ℝ)) :
    (beta U b T d : ℝ) ∈ Set.Icc 0 (U : ℝ) ∧
    ∀ z ∈ Set.Icc (0 : ℝ) (U : ℝ),
      explicitG U b T (beta U b T d) d ≤ explicitG U b T z d := by
  obtain ⟨N, rfl⟩ : ∃ N, T = N + 1 := ⟨T - 1, by omega⟩
  obtain ⟨hd0, hdU⟩ := hd
  have hgh := g_le_h U b hU hb N d hd0 hdU
  obtain ⟨hg0, hgN, -, -⟩ := gamma_spec U b hU hb N d hd0 hdU
  obtain ⟨hh0, hhN, -, -⟩ := gamma_spec U b hU hb (N+1) d hd0 hdU
  push_cast at hhN
  have sn := sg_nonneg' U b hU hb N d hd0 hdU
  have sp := sg_nonpos U b hU hb N d hd0 hdU
  set g := gamma U b N d with hgdef
  set h := gamma U b (N+1) d with hhdef
  have hbeta : (beta U b (N+1) d : ℝ) = cc U b N g h := by
    simp only [beta, cc, ← hhdef, if_neg (show ¬ h < g by omega)]
  set f := fun x => explicitG U b (N+1) x d with hf
  have hpc : ∀ j, g - 1 ≤ j → j ≤ N → ∀ t ∈ Icc (cc U b N g j) (cc U b N g (j+1)),
      f t = sg U b N g d j * t + kp U b N g d j :=
    fun j h1 h2 t ht => piece U b hU hb N d hd0 hdU j h1 h2 t ht
  have ccm := cc_mono U b hU hb N g hg0
  have hcU : cc U b N g (N+1) = U := by
    simp only [cc, if_neg (show ¬ (N:ℤ)+1 < g by omega)]; exact B_top U b hb N
  have hc0 : cc U b N g (g-1) = 0 := by simp [cc]
  have hcs : ∀ k, g - 1 ≤ k → k ≤ N → cc U b N g k ≤ cc U b N g (k+1) :=
    fun k h1 h2 => ccm k (k+1) h1 (by omega) (by omega)
  constructor
  · rw [hbeta]; constructor
    · have := ccm (g-1) h (by omega) (by omega) (by omega); rwa [hc0] at this
    · have := ccm h (N+1) (by omega) (by omega) le_rfl; rwa [hcU] at this
  intro z hz
  have step : ∀ k, g - 1 ≤ k → k ≤ N → f (cc U b N g (k+1)) - f (cc U b N g k) =
      sg U b N g d k * (cc U b N g (k+1) - cc U b N g k) := by
    intro k h1 h2
    rw [hpc k h1 h2 _ ⟨hcs k h1 h2, le_rfl⟩, hpc k h1 h2 _ ⟨le_rfl, hcs k h1 h2⟩]; ring
  have up : ∀ i j, h ≤ i → i ≤ j → j ≤ N+1 → f (cc U b N g i) ≤ f (cc U b N g j) :=
    mono_of_step (fun k => f (cc U b N g k)) h (N+1) (fun k hk1 hk2 => by
      have e := step k (by omega) (by omega)
      have s1 := sn k (by omega) hk1
      have s2 := hcs k (by omega) (by omega)
      have := mul_nonneg s1 (sub_nonneg.2 s2)
      linarith)
  have down : ∀ i j, g - 1 ≤ i → i ≤ j → j ≤ h → f (cc U b N g j) ≤ f (cc U b N g i) := by
    have := mono_of_step (fun k => -f (cc U b N g k)) (g-1) h (fun k hk1 hk2 => by
      have e := step k hk1 (by omega)
      have s1 := sp k hk1 (by omega) hk2
      have s2 := hcs k hk1 (by omega)
      have := mul_nonpos_of_nonpos_of_nonneg s1 (sub_nonneg.2 s2)
      linarith)
    intro i j a b c
    have := this i j a b c
    linarith
  obtain ⟨j, h1, h2, h3, h4⟩ : ∃ j, g - 1 ≤ j ∧ j ≤ N ∧ cc U b N g j ≤ z ∧ z ≤ cc U b N g (j+1) := by
    rcases hz.2.lt_or_eq with hzU | hzU
    · obtain ⟨j, h1, h2, h3, h4⟩ := coverR U b hU hb N g hg0 (by omega) z hz.1 hzU
      exact ⟨j, h1, h2, h3, h4.le⟩
    · refine ⟨N, by omega, le_rfl, ?_, ?_⟩
      · rw [hzU, ← hcU]; exact ccm N (N+1) (by omega) (by omega) le_rfl
      · rw [hzU, hcU]
  rw [hbeta]
  change f (cc U b N g h) ≤ f z
  have hfz := hpc j h1 h2 z ⟨h3, h4⟩
  by_cases hjh : h ≤ j
  · have hu := up h j le_rfl hjh (by omega)
    have hs := sn j h2 hjh
    have hfj := hpc j h1 h2 (cc U b N g j) ⟨le_rfl, hcs j h1 h2⟩
    have := mul_nonneg hs (sub_nonneg.2 h3)
    linarith
  · have hdn := down (j+1) h (by omega) (by omega) le_rfl
    have hs := sp j h1 h2 (by omega)
    have hfj := hpc j h1 h2 (cc U b N g (j+1)) ⟨hcs j h1 h2, le_rfl⟩
    have := mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.2 h4)
    linarith
