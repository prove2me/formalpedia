-- Prove2me | solution 1 for almost_nav_lemma2_greedy_failure
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:56:09.244732+00:00
-- url     : https://prove2.me/submissions/f7855ac4-211f-47a7-aa72-80755eef2325

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability
open Classical

/-- Position on the line: block `b = i / m` starts at `3 m b`. -/
def anX (m i : ℕ) : ℕ := i + 2 * m * (i / m)

noncomputable def anF (k m : ℕ) : Fin (k * m) → EuclideanSpace ℝ (Fin 2) :=
  fun i => PiLp.single 2 (0 : Fin 2) ((anX m i : ℕ) : ℝ)

/-- Every point links to the first point of each other block. -/
def anG (k m : ℕ) : Graph (Fin (k * m)) :=
  fun p => Finset.univ.filter fun r => r.val % m = 0 ∧ r.val / m ≠ p.val / m

lemma anX_cast (m i : ℕ) : (anX m i : ℝ) = 3 * m * ((i / m : ℕ) : ℝ) + ((i % m : ℕ) : ℝ) := by
  have h := Nat.div_add_mod i m
  have : anX m i = 3 * m * (i / m) + i % m := by unfold anX; nlinarith
  rw [this]; push_cast; ring

lemma anF_dist (k m : ℕ) (i j : Fin (k * m)) :
    dist (anF k m i) (anF k m j) = |(anX m i : ℝ) - anX m j| := by
  simp [anF, PiLp.dist_single_same, Real.dist_eq]

lemma an_same {m i j : ℕ} (hm : 0 < m) (h : i / m = j / m) :
    |(anX m i : ℝ) - anX m j| < m := by
  rw [anX_cast, anX_cast, h]
  have hi : ((i % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt i hm
  have hj : ((j % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt j hm
  have hi0 : (0 : ℝ) ≤ ((i % m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ ((j % m : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_sub_lt_iff]; constructor <;> linarith

lemma an_diff_lt {m i j : ℕ} (hm : 0 < m) (h : i / m < j / m) :
    (m : ℝ) < |(anX m i : ℝ) - anX m j| := by
  rw [anX_cast, anX_cast]
  have hb : ((i / m : ℕ) : ℝ) + 1 ≤ ((j / m : ℕ) : ℝ) := by exact_mod_cast h
  have hi : ((i % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt i hm
  have hj0 : (0 : ℝ) ≤ ((j % m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : (0 : ℝ) ≤ m * (((j / m : ℕ) : ℝ) - ((i / m : ℕ) : ℝ) - 1) :=
    mul_nonneg hm'.le (by linarith)
  rw [abs_sub_comm, lt_abs]; left; nlinarith

lemma an_diff {m i j : ℕ} (hm : 0 < m) (h : i / m ≠ j / m) :
    (m : ℝ) < |(anX m i : ℝ) - anX m j| := by
  rcases lt_or_gt_of_ne h with h | h
  · exact an_diff_lt hm h
  · rw [abs_sub_comm]; exact an_diff_lt hm h

theorem solution (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    ∃ (f : Fin (k * m) → EuclideanSpace ℝ (Fin 2)) (G : Graph (Fin (k * m))),
      Function.Injective f ∧
      IsAlmostNavigable (fun x y => dist (f x) (f y)) G (1 - 1 / (k : ℝ)) ∧
      ∀ s, k * m - k ≤ (Finset.univ.filter fun q =>
        ∀ t, GreedyReturns (fun x y => dist (f x) (f y)) G s q t → t ≠ q).card := by
  refine ⟨anF k m, anG k m, ?_, ?_, ?_⟩
  · -- injectivity: positions are strictly increasing
    have hX : StrictMono (fun i : Fin (k * m) => anX m i) := by
      intro i j hij
      have hij' : i.val < j.val := hij
      have : i.val / m ≤ j.val / m := Nat.div_le_div_right hij'.le
      have : 2 * m * (i.val / m) ≤ 2 * m * (j.val / m) := Nat.mul_le_mul_left _ this
      simp only [anX]; omega
    intro i j h
    have h0 : dist (anF k m i) (anF k m j) = 0 := by rw [h, dist_self]
    rw [anF_dist, abs_eq_zero, sub_eq_zero] at h0
    exact hX.injective (by exact_mod_cast h0)
  · intro p
    simp only [Fintype.card_fin]
    -- the other blocks lie in the progress set
    have hsub : (Finset.univ.filter fun r : Fin (k * m) => ¬ (r.val / m = p.val / m)) ⊆
        progressSet (fun x y => dist (anF k m x) (anF k m y)) (anG k m) p := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [progressSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : r.val / m * m < k * m := by
        have := Nat.div_mul_le_self r.val m
        exact lt_of_le_of_lt this r.isLt
      have hs : (r.val / m * m) / m = r.val / m := Nat.mul_div_cancel _ hm
      refine ⟨⟨r.val / m * m, hlt⟩, ?_, ?_⟩
      · simp only [anG, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.mul_mod_left _ _, by rw [hs]; exact hr⟩
      · rw [anF_dist, anF_dist]
        exact lt_trans (an_same hm hs) (an_diff hm (Ne.symm hr))
    have hsame : (Finset.univ.filter fun r : Fin (k * m) => r.val / m = p.val / m).card ≤ m := by
      have := Finset.card_le_card_of_injOn (fun r : Fin (k * m) => r.val)
        (s := Finset.univ.filter fun r : Fin (k * m) => r.val / m = p.val / m)
        (t := Finset.Ico (m * (p.val / m)) (m * (p.val / m) + m)) (by
          intro r hr
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [Finset.mem_coe, Finset.mem_Ico]
          have h1 := Nat.div_add_mod r.val m
          have h2 := Nat.mod_lt r.val hm
          rw [hr] at h1
          constructor <;> omega)
        (fun a _ b _ hab => Fin.ext hab)
      simpa using this
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k * m)))) (fun r : Fin (k * m) => r.val / m = p.val / m)
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    have hc := Finset.card_le_card hsub
    have hc' : (k * m : ℝ) ≤ ((progressSet (fun x y => dist (anF k m x) (anF k m y))
        (anG k m) p).card : ℝ) + m := by
      have : k * m ≤ (progressSet (fun x y => dist (anF k m x) (anF k m y))
        (anG k m) p).card + m := by omega
      exact_mod_cast this
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < k := by linarith
    have hinv : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact hk'
    have heq : (1 - 1 / (k : ℝ)) * (((k * m : ℕ) : ℝ) - 1) = k * m - m - 1 + 1 / k := by
      push_cast; field_simp; ring
    rw [heq]; linarith
  · intro s
    set T : Finset (Fin (k * m)) :=
      Finset.univ.filter fun r => r.val % m = 0 ∧ r.val / m ≠ s.val / m with hT
    have hbad : (Finset.univ.filter fun q => ¬ ∀ t,
        GreedyReturns (fun x y => dist (anF k m x) (anF k m y)) (anG k m) s q t → t ≠ q) ⊆
        insert s T := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hq
      obtain ⟨t, ⟨hR, _⟩, rfl⟩ := hq
      rw [Finset.mem_insert]
      rcases hR.cases_head with h | ⟨y, hy, _⟩
      · left; exact h.symm
      right
      rcases hR.cases_tail with h | ⟨x, _, hx⟩
      · exact absurd h.symm (by
          intro hst; subst hst
          have h3 := hy.2.1
          simp only [dist_self] at h3
          exact absurd h3 (not_lt.mpr dist_nonneg))
      have hq0 : t.val % m = 0 := by
        have := hx.1
        simp only [anG, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this.1
      have hy' := hy.1
      simp only [anG, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hq0, fun hts => ?_⟩
      have h1 := an_same hm hts.symm (i := s.val) (j := t.val)
      have h2 := an_diff hm (i := y.val) (j := t.val) (by rw [hts]; exact hy'.2)
      have h3 := hy.2.1
      simp only [anF_dist] at h3
      linarith
    have hTcard : T.card ≤ k - 1 := by
      have hsk : s.val / m < k := (Nat.div_lt_iff_lt_mul hm).mpr s.isLt
      have := Finset.card_le_card_of_injOn (fun r : Fin (k * m) => r.val / m) (s := T)
        (t := (Finset.range k).erase (s.val / m)) (by
          intro r hr
          simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
          exact ⟨hr.2, (Nat.div_lt_iff_lt_mul hm).mpr r.isLt⟩)
        (by
          intro a ha b hb hab
          simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h1 := Nat.div_add_mod a.val m
          have h2 := Nat.div_add_mod b.val m
          simp only at hab
          apply Fin.ext
          rw [ha.1, hab] at h1; rw [hb.1] at h2; omega)
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hsk), Finset.card_range] at this
      exact this
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k * m)))) (fun q => ∀ t,
        GreedyReturns (fun x y => dist (anF k m x) (anF k m y)) (anG k m) s q t → t ≠ q)
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    have hb1 := Finset.card_le_card hbad
    have hb2 := Finset.card_insert_le s T
    omega
