-- Prove2me | solution 1 for ChoresWMMS.claim_6_prefix_domination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:03:10.742813+00:00
-- url     : https://prove2.me/submissions/72e54d94-b7b6-40db-8ae0-3cacf93ce228

import Theorems.hex_1c.hex_08.Thm_ChoresWMMS_d_le_L

open ChoresWMMS Finset in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) (a : Fin n) :
    (∀ e : Fin m, e.val + 1 ≤ lastAbove I a (groupWeight I r) → groupWeight I r < I.v a e) ∧
    (∀ e : Fin m, lastAbove I a (groupWeight I r) < e.val + 1 → I.v a e ≤ groupWeight I r) ∧
    (∀ h : ℕ, h ≤ lastAbove I a (groupWeight I r) → proxyCost I r h = groupWeight I r) ∧
    proxySum I r 1 (lastAbove I a (groupWeight I r)) ≤
      I.cost a (itemInterval 1 (lastAbove I a (groupWeight I r))) := by
  set d := lastAbove I a (groupWeight I r) with hd
  have hido : ∀ i, Antitone (I.v i) := hI.2.2.2.2.2.2.1
  -- (1) items up to d are expensive
  have h1 : ∀ e : Fin m, e.val + 1 ≤ d → groupWeight I r < I.v a e := by
    intro e he
    have hne : (univ.filter fun e : Fin m => groupWeight I r < I.v a e).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have : d = 0 := by rw [hd]; unfold lastAbove; rw [hne]; rfl
      omega
    obtain ⟨e', he', hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun e : Fin m => e.val + 1)
    simp only [mem_filter, mem_univ, true_and] at he'
    have hsup' : d = e'.val + 1 := hsup
    have : e ≤ e' := by rw [Fin.le_def]; omega
    exact lt_of_lt_of_le he' (hido a this)
  -- (2) items after d are cheap
  have h2 : ∀ e : Fin m, d < e.val + 1 → I.v a e ≤ groupWeight I r := by
    intro e he
    by_contra hlt
    push Not at hlt
    have : e.val + 1 ≤ d := by
      rw [hd]; unfold lastAbove
      exact Finset.le_sup (f := fun e : Fin m => e.val + 1) (by simp [hlt])
    omega
  -- (3) proxy cost is w_r up to d
  have hdL : (d : ℝ) ≤ threshold I r := (d_le_L I hI r hr1 hrk).1 a
  have h3 : ∀ h : ℕ, h ≤ d → proxyCost I r h = groupWeight I r := by
    intro h hh
    unfold proxyCost
    simp only
    have hmem : r ∈ (Icc r (numGroups I)).filter (fun q =>
        (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) := by
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨le_rfl, hrk⟩, ?_⟩
      have : (h : ℝ) ≤ d := by exact_mod_cast hh
      have : (0 : ℝ) ≤ ∑ s ∈ Icc r r, (groupSize I s : ℝ) :=
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      linarith
    rw [dif_pos ⟨r, hmem⟩]
    congr 1
    apply le_antisymm (Finset.min'_le _ r hmem)
    apply Finset.le_min'
    intro q hq
    simp only [mem_filter, mem_Icc] at hq
    exact hq.1.1
  refine ⟨h1, h2, h3, ?_⟩
  -- (4) summation
  have hdm : d ≤ m := by
    rw [hd]; unfold lastAbove
    apply Finset.sup_le
    intro e _; exact e.isLt
  have hint : itemInterval (m := m) 1 d = univ.filter fun e : Fin m => (e : ℕ) < d := by
    ext e; simp only [itemInterval, mem_filter, mem_univ, true_and]; omega
  have hcard : (itemInterval (m := m) 1 d).card = d := by
    rw [hint, Fin.card_filter_val_lt]; omega
  have hlow : (d : ℝ) * groupWeight I r ≤ I.cost a (itemInterval (m := m) 1 d) := by
    unfold Instance.cost
    have := Finset.card_nsmul_le_sum (itemInterval (m := m) 1 d) (fun e => I.v a e) (groupWeight I r)
      (fun e he => by
        simp only [itemInterval, mem_filter, mem_univ, true_and] at he
        exact (h1 e he.2).le)
    rw [hcard, nsmul_eq_mul] at this
    exact this
  have hP : proxySum I r 1 d = (d : ℝ) * groupWeight I r := by
    unfold proxySum
    rw [Finset.sum_congr rfl (fun h hh => h3 h (Finset.mem_Icc.mp hh).2), sum_const,
      Nat.card_Icc, nsmul_eq_mul]
    congr 1
  rw [hP]; exact hlow
