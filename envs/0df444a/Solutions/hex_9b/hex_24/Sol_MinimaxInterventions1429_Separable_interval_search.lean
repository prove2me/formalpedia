-- Prove2me | solution 1 for MinimaxInterventions1429.Separable.interval_search
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:40:51.842084+00:00
-- url     : https://prove2.me/submissions/e9aa414b-cd48-4632-a382-2f45f0c1c371

import Definitions.hex_ca.hex_3d.Def_MinimaxInterventions1429_Separable_ObservationLaws

open MinimaxInterventions1429.Separable

theorem MinimaxInterventions1429_interval_search_aux (x ψ : ℝ) :
    ∀ (bits : List Bool) (b : ℝ × ℝ), b.1 ≤ x → x ≤ b.2 →
      (∀ i : ℕ, ∀ hi : i < bits.length,
        let t := ((bits.take i).foldl (intervalUpdate ψ) b).1 / 2 +
          ((bits.take i).foldl (intervalUpdate ψ) b).2 / 2
        if bits[i] then x ≤ t + ψ else t - ψ ≤ x) →
      (bits.foldl (intervalUpdate ψ) b).1 ≤ x ∧ x ≤ (bits.foldl (intervalUpdate ψ) b).2 ∧
      ((bits.foldl (intervalUpdate ψ) b).2 - (bits.foldl (intervalUpdate ψ) b).1 - 2 * ψ) *
          2 ^ bits.length ≤ b.2 - b.1 - 2 * ψ := by
  intro bits
  induction bits with
  | nil => intro b h1 h2 _; simp [h1, h2]
  | cons a l ih =>
    intro b h1 h2 hb
    have h0 := hb 0 (by simp)
    simp only [List.take_zero, List.foldl_nil, List.getElem_cons_zero] at h0
    have hstep : (intervalUpdate ψ b a).1 ≤ x ∧ x ≤ (intervalUpdate ψ b a).2 ∧
        ((intervalUpdate ψ b a).2 - (intervalUpdate ψ b a).1 - 2 * ψ) * 2 ≤
          b.2 - b.1 - 2 * ψ := by
      cases a <;> simp only [intervalUpdate, Bool.false_eq_true, if_true, if_false] at h0 ⊢
      · refine ⟨max_le h1 (by linarith), h2, ?_⟩
        have := le_max_right b.1 ((b.1 + b.2) / 2 - ψ)
        linarith
      · refine ⟨h1, le_min h2 (by linarith), ?_⟩
        have := min_le_right b.2 ((b.1 + b.2) / 2 + ψ)
        linarith
    obtain ⟨s1, s2, s3⟩ := hstep
    have hl : ∀ i : ℕ, ∀ hi : i < l.length,
        let t := ((l.take i).foldl (intervalUpdate ψ) (intervalUpdate ψ b a)).1 / 2 +
          ((l.take i).foldl (intervalUpdate ψ) (intervalUpdate ψ b a)).2 / 2
        if l[i] then x ≤ t + ψ else t - ψ ≤ x := by
      intro i hi
      have := hb (i + 1) (by simp; omega)
      simpa [List.take_succ_cons, List.foldl_cons] using this
    obtain ⟨r1, r2, r3⟩ := ih (intervalUpdate ψ b a) s1 s2 hl
    refine ⟨by simpa using r1, by simpa using r2, ?_⟩
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    nlinarith [pow_pos (two_pos : (0:ℝ) < 2) l.length]

theorem solution (x ψ : ℝ) (T : ℕ) (hT : 1 ≤ T)
    (hx : -1 ≤ x ∧ x ≤ 1) (hψ : 0 ≤ ψ) (bits : List Bool) (hlen : bits.length = T)
    (hbits : ∀ i : Fin bits.length,
      let t := MinimaxInterventions1429.Separable.intervalThreshold ψ (bits.take i.val)
      if bits.get i then x ≤ t + ψ else t - ψ ≤ x) :
    -1 ≤ MinimaxInterventions1429.Separable.intervalEstimate ψ bits ∧
      MinimaxInterventions1429.Separable.intervalEstimate ψ bits ≤ 1 ∧
      |MinimaxInterventions1429.Separable.intervalEstimate ψ bits - x| ≤
        ψ + MinimaxInterventions1429.Separable.eta T := by
  have hb : ∀ i : ℕ, ∀ hi : i < bits.length,
      let t := ((bits.take i).foldl (intervalUpdate ψ) (-1, 1)).1 / 2 +
        ((bits.take i).foldl (intervalUpdate ψ) (-1, 1)).2 / 2
      if bits[i] then x ≤ t + ψ else t - ψ ≤ x := by
    intro i hi
    have := hbits ⟨i, hi⟩
    simp only [intervalThreshold, intervalBounds, add_div, List.get_eq_getElem] at this
    exact this
  obtain ⟨r1, r2, r3⟩ :=
    MinimaxInterventions1429_interval_search_aux x ψ bits (-1, 1) hx.1 hx.2 hb
  set lo := (bits.foldl (intervalUpdate ψ) (-1, 1)).1
  set hi := (bits.foldl (intervalUpdate ψ) (-1, 1)).2
  have hpos : (0 : ℝ) < 2 ^ T := by positivity
  have heta : eta T * 2 ^ T = 1 := by
    simp only [eta, zpow_neg, zpow_natCast]; field_simp
  rw [hlen] at r3
  have hw : (hi - lo - 2 * ψ) ≤ 2 * eta T := by
    have : (hi - lo - 2 * ψ) * 2 ^ T ≤ (2 * eta T) * 2 ^ T := by
      rw [mul_assoc, heta]; simp at r3; linarith
    exact le_of_mul_le_mul_right this hpos
  have hm : |(lo + hi) / 2 - x| ≤ ψ + eta T := by
    rw [abs_le]; constructor <;> linarith
  have hest : intervalEstimate ψ bits = clip ((lo + hi) / 2) := rfl
  rw [hest]
  simp only [clip]
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _), ?_⟩
  refine le_trans ?_ hm
  set m := (lo + hi) / 2
  have a1 := le_abs_self (m - x)
  have a2 := neg_abs_le (m - x)
  rcases le_total 1 m with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num : (-1:ℝ) ≤ 1), abs_le]
    constructor <;> linarith [hx.2]
  · rw [min_eq_right h]
    rcases le_total (-1) m with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_le]
      constructor <;> linarith [hx.1]
