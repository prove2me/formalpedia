-- Prove2me | solution 1 for MindUpload.OneLostAudit.oneLostAuditCapacityV2
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:26:13.143335+00:00
-- url     : https://prove2.me/submissions/a265f16d-022e-4ff4-8b60-abedd6e141e2

import Definitions.hex_f5.hex_73.Def_MindUpload_OneLostAudit_admissible
import Mathlib.Data.Nat.Init
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

open MindUpload.OneLostAudit

lemma admissible_head {cap a : ℕ} {gs : List ℕ} (h : admissible cap (a :: gs)) :
    1 ≤ a ∧ a < cap := by
  cases gs with
  | nil => exact h
  | cons b tl => exact ⟨h.1, h.2.1⟩

lemma admissible_tail {cap a : ℕ} {gs : List ℕ} (h : admissible cap (a :: gs)) :
    admissible cap gs := by
  cases gs with
  | nil => trivial
  | cons b tl => exact h.2.2.2

lemma length_le_sum {cap : ℕ} : ∀ (gs : List ℕ),
    admissible cap gs → gs.length ≤ gs.sum := by
  intro gs
  induction gs with
  | nil =>
      intro _
      exact Nat.zero_le _
  | cons a gs ih =>
      intro h
      have h1 := (admissible_head h).1
      have h2 := ih (admissible_tail h)
      simp only [List.length_cons, List.sum_cons]
      omega

lemma sum_le_bound_aux {cap : ℕ} : ∀ (n : ℕ) (gs : List ℕ), gs.length = n →
    admissible cap gs → gs.sum ≤ (n / 2) * cap + (n % 2) * (cap - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro gs hlen h
      cases gs with
      | nil =>
          have hn : n = 0 := by simpa using hlen.symm
          subst hn
          simp
      | cons a gs =>
          cases gs with
          | nil =>
              have ha := (admissible_head h).2
              have hn : n = 1 := by simpa using hlen.symm
              subst hn
              simp only [List.sum_cons, List.sum_nil, add_zero]
              omega
          | cons b tl =>
              have hab : a + b ≤ cap := h.2.2.1
              have hadm : admissible cap (b :: tl) := h.2.2.2
              have hn2 : 2 ≤ n := by
                simp only [List.length_cons] at hlen
                omega
              have htl_len : tl.length = n - 2 := by
                simp only [List.length_cons] at hlen
                omega
              have ih' := ih (n - 2) (by omega) tl htl_len (admissible_tail hadm)
              have hdiv : (n - 2) / 2 = n / 2 - 1 := by omega
              have hmod : (n - 2) % 2 = n % 2 := by omega
              rw [hdiv, hmod] at ih'
              have hmul : (n / 2 - 1) * cap + cap = (n / 2) * cap := by
                have h1n : 1 ≤ n / 2 := by omega
                conv_rhs => rw [← Nat.sub_add_cancel h1n]
                rw [Nat.right_distrib]
                omega
              simp only [List.sum_cons]
              omega

lemma sum_le_bound {cap : ℕ} (gs : List ℕ) (h : admissible cap gs) :
    gs.sum ≤ (gs.length / 2) * cap + (gs.length % 2) * (cap - 1) :=
  sum_le_bound_aux gs.length gs rfl h

lemma length_le_bound {cap : ℕ} (hc : 2 ≤ cap) (m : ℕ) :
    m ≤ (m / 2) * cap + (m % 2) * (cap - 1) := by
  have hm : m = 2 * (m / 2) + m % 2 := by
    have hdm := Nat.div_add_mod m 2
    omega
  have h1 : (m / 2) * 2 ≤ (m / 2) * cap :=
    Nat.mul_le_mul (Nat.le_refl _) hc
  have h2 : m % 2 ≤ (m % 2) * (cap - 1) := by
    have h3 : (1 : ℕ) ≤ cap - 1 := by omega
    have h4 := Nat.mul_le_mul (Nat.le_refl (m % 2)) h3
    simpa using h4
  omega

lemma exists_admissible_aux {cap : ℕ} (hc : 2 ≤ cap) : ∀ (n span : ℕ),
    n ≤ span → span ≤ (n / 2) * cap + (n % 2) * (cap - 1) →
    ∃ gs : List ℕ, gs.length = n ∧ gs.sum = span ∧ admissible cap gs := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro span h1 h2
      rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
      · have hspan : span = 0 := by
          have h2' : span ≤ 0 := by simpa using h2
          omega
        subst hspan
        refine ⟨[], rfl, rfl, ?_⟩
        trivial
      · have h2' : span ≤ cap - 1 := by
          have hd1 : (1 / 2 : ℕ) = 0 := rfl
          have hm1 : (1 % 2 : ℕ) = 1 := rfl
          rw [hd1, hm1] at h2
          simpa using h2
        refine ⟨[span], rfl, by simp, ⟨h1, by omega⟩⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hB : ((m + 2) / 2) * cap + ((m + 2) % 2) * (cap - 1)
            = ((m / 2) * cap + (m % 2) * (cap - 1)) + cap := by
          have hd : (m + 2) / 2 = m / 2 + 1 := by omega
          have hmd : (m + 2) % 2 = m % 2 := by omega
          rw [hd, hmd, Nat.right_distrib]
          omega
        rw [hB] at h2
        have hBm : m ≤ (m / 2) * cap + (m % 2) * (cap - 1) :=
          length_le_bound hc m
        by_cases hcase : span ≤ (m + 2) + (cap - 2)
        · obtain ⟨gs, hlen, hsum, hadm⟩ := ih m (by omega) m (Nat.le_refl _) hBm
          refine ⟨(span - m - 1) :: 1 :: gs, ?_, ?_, ?_⟩
          · simp [hlen]
          · simp only [List.sum_cons, hsum]
            omega
          · have ha1 : 1 ≤ span - m - 1 := by omega
            have ha2 : span - m - 1 < cap := by omega
            have ha3 : (span - m - 1) + 1 ≤ cap := by omega
            refine ⟨ha1, ha2, ha3, ?_⟩
            cases gs with
            | nil => exact ⟨Nat.le_refl 1, by omega⟩
            | cons b tl =>
                have hb := (admissible_head hadm).2
                exact ⟨Nat.le_refl 1, by omega, by omega, hadm⟩
        · obtain ⟨gs, hlen, hsum, hadm⟩ :=
            ih m (by omega) (span - cap) (by omega) (by omega)
          refine ⟨(cap - 1) :: 1 :: gs, ?_, ?_, ?_⟩
          · simp [hlen]
          · simp only [List.sum_cons, hsum]
            omega
          · refine ⟨by omega, by omega, by omega, ?_⟩
            cases gs with
            | nil => exact ⟨Nat.le_refl 1, by omega⟩
            | cons b tl =>
                have hb := (admissible_head hadm).2
                exact ⟨Nat.le_refl 1, by omega, by omega, hadm⟩


theorem solution (cap n span : ℕ) (hc : 2 ≤ cap) :
    (∃ gs : List ℕ, gs.length = n ∧ gs.sum = span ∧
      admissible cap gs) ↔
      n ≤ span ∧ span ≤ (n / 2) * cap + (n % 2) * (cap - 1) := by
  constructor
  · rintro ⟨gs, hlen, hsum, hadm⟩
    subst hlen
    subst hsum
    exact ⟨length_le_sum gs hadm,
      sum_le_bound gs hadm⟩
  · rintro ⟨h1, h2⟩
    exact exists_admissible_aux hc n span h1 h2
