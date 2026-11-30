-- Prove2me | solution 1 for LefebvreVariations.rate_monotonic_harmonic_two_tasks
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:19:51.217938+00:00
-- url     : https://prove2.me/submissions/fafa9f18-07a9-4c42-95f9-987748b6f928

import Mathlib

theorem rmh_rel (t T : ℕ) (hT : 1 ≤ T) :
    ((Finset.range (t + 1)).filter (fun k => k * T ≤ t)).card = t / T + 1 := by
  have : (Finset.range (t + 1)).filter (fun k => k * T ≤ t) = Finset.range (t / T + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    simp only [Nat.lt_succ_iff]
    rw [Nat.le_div_iff_mul_le (by omega)]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      nlinarith
  rw [this, Finset.card_range]

theorem rmh_succ (σ : ℕ → Option (Fin 2)) (i : Fin 2) (t : ℕ) :
    ((Finset.range (t + 1)).filter (fun s => σ s = some i)).card =
      ((Finset.range t).filter (fun s => σ s = some i)).card + if σ t = some i then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem rmh_mono (σ : ℕ → Option (Fin 2)) (i : Fin 2) {a b : ℕ} (h : a ≤ b) :
    ((Finset.range a).filter (fun s => σ s = some i)).card ≤
      ((Finset.range b).filter (fun s => σ s = some i)).card := by
  apply Finset.card_le_card
  intro x
  simp only [Finset.mem_filter, Finset.mem_range]
  exact fun hx => ⟨by omega, hx.2⟩

theorem solution (C T : Fin 2 → ℕ)
    (hC : ∀ i, 1 ≤ C i) (hCT : ∀ i, C i ≤ T i) (hdvd : T 0 ∣ T 1)
    (hU : ∑ i, (C i : ℝ) / (T i : ℝ) ≤ 1)
    (σ : ℕ → Option (Fin 2))
    (hσ : ∀ (t : ℕ) (i : Fin 2), σ t = some i ↔
      (((Finset.range t).filter (fun s => σ s = some i)).card <
          C i * ((Finset.range (t + 1)).filter (fun k => k * T i ≤ t)).card) ∧
      ∀ j : Fin 2, (T j < T i ∨ (T j = T i ∧ j < i)) →
        C j * ((Finset.range (t + 1)).filter (fun k => k * T j ≤ t)).card ≤
          ((Finset.range t).filter (fun s => σ s = some j)).card)
    (i : Fin 2) (k : ℕ) :
    (k + 1) * C i ≤
      ((Finset.range ((k + 1) * T i)).filter (fun s => σ s = some i)).card := by
  set S : Fin 2 → ℕ → ℕ := fun i t => ((Finset.range t).filter (fun s => σ s = some i)).card
    with hSdef
  have hSsucc : ∀ i t, S i (t + 1) = S i t + if σ t = some i then 1 else 0 :=
    fun i t => rmh_succ σ i t
  have hSmono : ∀ i a b, a ≤ b → S i a ≤ S i b := fun i a b h => rmh_mono σ i h
  have hC0 := hC 0
  have hC1 := hC 1
  have hCT0 := hCT 0
  have hCT1 := hCT 1
  obtain ⟨n, hn⟩ := hdvd
  have hT0 : 1 ≤ T 0 := le_trans hC0 hCT0
  have hT1 : 1 ≤ T 1 := le_trans hC1 hCT1
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hn; omega
    · exact h
  have hT01 : T 0 ≤ T 1 := by rw [hn]; nlinarith
  -- utilization ≤ 1 as an integer inequality
  have hUnat : C 0 * n + C 1 ≤ T 1 := by
    rw [Fin.sum_univ_two] at hU
    have hT0r : (0 : ℝ) < T 0 := by exact_mod_cast hT0
    have hT1r : (0 : ℝ) < T 1 := by exact_mod_cast hT1
    have h1 : (C 0 : ℝ) / T 0 = C 0 * n / T 1 := by
      rw [hn]; push_cast; field_simp
    rw [h1, ← add_div, div_le_one hT1r] at hU
    exact_mod_cast hU
  -- σ characterisation for task 0
  have hσ0 : ∀ t, σ t = some 0 ↔ S 0 t < C 0 * (t / T 0 + 1) := by
    intro t
    rw [hσ t 0, rmh_rel t _ hT0]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      intro j hj
      fin_cases j
      · simp at hj
      · simp at hj; omega
  -- σ for task 1 (only the direction we need)
  have hσ1 : ∀ t, S 1 t < C 1 * (t / T 1 + 1) → C 0 * (t / T 0 + 1) ≤ S 0 t → σ t = some 1 := by
    intro t h1 h0
    rw [hσ t 1, rmh_rel t _ hT1]
    refine ⟨h1, ?_⟩
    intro j hj
    fin_cases j
    · simpa [rmh_rel t _ hT0] using h0
    · simp at hj
  -- exact service of task 0
  have hS0 : ∀ q r, r ≤ T 0 → S 0 (q * T 0 + r) = q * C 0 + min r (C 0) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      induction r with
      | zero => simp [hSdef]
      | succ r ih =>
        have ih' := ih (by omega)
        simp only [zero_mul, zero_add] at ih' ⊢
        rw [hSsucc]
        have hdiv : r / T 0 = 0 := Nat.div_eq_of_lt (by omega)
        by_cases hrc : r < C 0
        · have : σ r = some 0 := (hσ0 r).2 (by rw [ih', hdiv]; omega)
          rw [if_pos this, ih']; omega
        · have : ¬ σ r = some 0 := fun h => by
            have := (hσ0 r).1 h; rw [ih', hdiv] at this; omega
          rw [if_neg this, ih']; omega
    | succ q ihq =>
      intro r hr
      induction r with
      | zero =>
        have := ihq (T 0) le_rfl
        rw [show (q + 1) * T 0 + 0 = q * T 0 + T 0 by ring, this]
        rw [min_eq_right hCT0]; simp; ring
      | succ r ih =>
        have ih' := ih (by omega)
        rw [show (q + 1) * T 0 + (r + 1) = (q + 1) * T 0 + r + 1 by ring, hSsucc]
        have hdiv : ((q + 1) * T 0 + r) / T 0 = q + 1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
          simp
        have e : C 0 * (q + 1 + 1) = (q + 1) * C 0 + C 0 := by ring
        by_cases hrc : r < C 0
        · have : σ ((q + 1) * T 0 + r) = some 0 :=
            (hσ0 _).2 (by rw [ih', hdiv]; omega)
          rw [if_pos this, ih']; omega
        · have : ¬ σ ((q + 1) * T 0 + r) = some 0 := fun h => by
            have := (hσ0 _).1 h; rw [ih', hdiv] at this; omega
          rw [if_neg this, ih']; omega
  fin_cases i
  · -- task 0
    show (k + 1) * C 0 ≤ S 0 ((k + 1) * T 0)
    have := hS0 (k + 1) 0 (by omega)
    simp only [add_zero, min_eq_left (Nat.zero_le _)] at this
    omega
  · -- task 1
    show (k + 1) * C 1 ≤ S 1 ((k + 1) * T 1)
    -- free slots inside one T0-subwindow of window m
    have hB : ∀ m j, m * n ≤ j → j + 1 ≤ (m + 1) * n → ∀ d, d ≤ T 0 - C 0 →
        min (C 1 * (m + 1)) (S 1 (j * T 0 + C 0) + d) ≤ S 1 (j * T 0 + C 0 + d) := by
      intro m j hmj hjm d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have ih' := ih (by omega)
        rw [show j * T 0 + C 0 + (d + 1) = j * T 0 + C 0 + d + 1 by omega, hSsucc]
        set t := j * T 0 + C 0 + d with ht
        by_cases hD : C 1 * (m + 1) ≤ S 1 t
        · split_ifs <;> omega
        · have hdiv1 : t / T 1 = m := by
            have h1 : t < j * T 0 + T 0 := by omega
            have h2 : (j + 1) * T 0 ≤ (m + 1) * n * T 0 := Nat.mul_le_mul_right _ hjm
            have h3 : m * n * T 0 ≤ j * T 0 := Nat.mul_le_mul_right _ hmj
            apply Nat.div_eq_of_lt_le
            · rw [hn]; nlinarith
            · rw [hn]; nlinarith
          have hdiv0 : t / T 0 = j := by
            rw [ht, Nat.add_assoc, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
              Nat.div_eq_of_lt (by omega)]
            simp
          have hs0 : S 0 t = j * C 0 + C 0 := by
            rw [ht, Nat.add_assoc, hS0 j (C 0 + d) (by omega)]
            rw [min_eq_right (by omega)]
          have := hσ1 t (by rw [hdiv1]; omega) (by rw [hdiv0, hs0]; ring_nf; omega)
          rw [if_pos this]; omega
    have hC : ∀ m l, l ≤ n →
        min (C 1 * (m + 1)) (S 1 (m * n * T 0) + l * (T 0 - C 0)) ≤ S 1 ((m * n + l) * T 0) := by
      intro m l
      induction l with
      | zero => intro _; simp
      | succ l ih =>
        intro hl
        have ih' := ih (by omega)
        have hb := hB m (m * n + l) (by omega) (by nlinarith) (T 0 - C 0) le_rfl
        have he : (m * n + l) * T 0 + C 0 + (T 0 - C 0) = (m * n + (l + 1)) * T 0 := by
          rw [Nat.add_assoc, Nat.add_sub_cancel' hCT0]; ring
        rw [he] at hb
        have hm := hSmono 1 ((m * n + l) * T 0) ((m * n + l) * T 0 + C 0) (by omega)
        rw [Nat.add_mul l 1, one_mul]
        omega
    have hmain : ∀ m, m * C 1 ≤ S 1 (m * T 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h := hC m n le_rfl
        have e1 : m * n * T 0 = m * T 1 := by rw [hn]; ring
        have e2 : (m * n + n) * T 0 = (m + 1) * T 1 := by rw [hn]; ring
        rw [e1, e2] at h
        have hfree : C 1 ≤ n * (T 0 - C 0) := by
          rw [Nat.mul_sub]
          have := Nat.mul_le_mul_left n hCT0
          rw [hn] at hUnat
          rw [Nat.mul_comm n (T 0), Nat.mul_comm n (C 0)] at *
          omega
        have : (m + 1) * C 1 = C 1 * (m + 1) := by ring
        have : C 1 * (m + 1) = m * C 1 + C 1 := by ring
        omega
    exact hmain (k + 1)
