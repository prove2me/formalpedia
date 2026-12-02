-- Prove2me | solution 1 for EvasivePatterns.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:10:25.022277+00:00
-- url     : https://prove2.me/submissions/c61aba1a-1145-4262-9032-e6594a2f8715

import Mathlib
import Definitions.hex_39.hex_6d.Def_EvasivePatterns_periods
set_option autoImplicit false
set_option maxHeartbeats 4000000
open EvasivePatterns

private theorem period_mul {α : Type*} (P : List α) {p : ℕ}
    (hp : P.HasPeriod p) (k : ℕ) : P.HasPeriod (k * p) := by
  rw [List.hasPeriod_iff_getElem?]
  intro i hi
  have hi0 : i < P.length := by omega
  have hik : i + k * p < P.length := by omega
  calc
    P[i]? = P[i % p]? := (hp.getElem?_mod p i P hi0).symm
    _ = P[(i + k * p) % p]? := by simp [Nat.add_mod, Nat.mul_mod]
    _ = P[i + k * p]? := hp.getElem?_mod p (i + k * p) P hik

private theorem min_period_facts {α : Type*} [DecidableEq α]
    (P : List α) (hP : P ≠ []) :
    0 < minPeriod P ∧ minPeriod P ≤ P.length ∧ P.HasPeriod (minPeriod P) ∧
    ∀ q ∈ periods P, minPeriod P ≤ q := by
  have hm : 0 < P.length := List.length_pos_iff.mpr hP
  have hmP : P.length ∈ periods P := by
    simp only [periods, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hm, le_rfl⟩, List.hasPeriod_of_length_le P P.length le_rfl⟩
  have hne : (periods P : Set ℕ).Nonempty := ⟨P.length, hmP⟩
  have hp : minPeriod P ∈ periods P := Nat.sInf_mem hne
  have hp' : (1 ≤ minPeriod P ∧ minPeriod P ≤ P.length) ∧
      P.HasPeriod (minPeriod P) := by simpa [periods] using hp
  exact ⟨hp'.1.1, hp'.1.2, hp'.2, fun q hq => Nat.sInf_le hq⟩

private theorem period_short_dvd {α : Type*} [DecidableEq α]
    (P : List α) (hP : P ≠ []) {q : ℕ} (hq : q ∈ periods P)
    (hshort : q ≤ P.length - minPeriod P) : minPeriod P ∣ q := by
  obtain ⟨hp0, hpm, hpper, hpmin⟩ := min_period_facts P hP
  have hqp : P.HasPeriod q := (Finset.mem_filter.mp hq).2
  have hg0 : 0 < (minPeriod P).gcd q := Nat.gcd_pos_of_pos_left q hp0
  have hgp : (minPeriod P).gcd q ≤ minPeriod P := Nat.gcd_le_left q hp0
  have hgper : P.HasPeriod ((minPeriod P).gcd q) :=
    hpper.gcd hqp (by omega)
  have hgm : (minPeriod P).gcd q ∈ periods P := by
    simp only [periods, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hg0, le_trans hgp hpm⟩, hgper⟩
  have heq : (minPeriod P).gcd q = minPeriod P := le_antisymm hgp (hpmin _ hgm)
  rw [← heq]
  exact Nat.gcd_dvd_right _ _

theorem solution {α : Type*} [DecidableEq α] (P : List α) (hP : P ≠ []) :
    1 ≤ P.length / minPeriod P ∧ P.length % minPeriod P < minPeriod P ∧
    ∃ E : Finset ℕ,
      periodSupport P =
          (Finset.range (P.length / minPeriod P + 1)).image (fun j => j * minPeriod P) ∪ E ∧
        (∀ e ∈ E, max (minPeriod P) (P.length - minPeriod P) < e ∧ e ≤ P.length) ∧
        (∀ e ∈ E, ¬ minPeriod P ∣ e) ∧
        Set.InjOn (fun e => e % minPeriod P) (E : Set ℕ) := by
  classical
  obtain ⟨hp0, hpm, hpper, hpmin⟩ := min_period_facts P hP
  let E := (periods P).filter (fun e => ¬ minPeriod P ∣ e)
  have hEb : ∀ e ∈ E, max (minPeriod P) (P.length - minPeriod P) < e ∧
      e ≤ P.length := by
    intro e he
    obtain ⟨hep, hend⟩ := Finset.mem_filter.mp he
    have hepmin := hpmin e hep
    have hepmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hep).1).2
    have hne : e ≠ minPeriod P := by
      intro heq
      exact hend (heq ▸ dvd_refl _)
    have hlate : P.length - minPeriod P < e := by
      by_contra hn
      exact hend (period_short_dvd P hP hep (by omega))
    exact ⟨max_lt (by omega) hlate, hepmax⟩
  refine ⟨(Nat.one_le_div_iff hp0).2 hpm, Nat.mod_lt _ hp0, E, ?_, hEb,
    (fun e he => (Finset.mem_filter.mp he).2), ?_⟩
  · ext e
    constructor
    · intro he
      have hem : e ≤ P.length := by
        rcases Finset.mem_insert.mp he with rfl | he
        · omega
        · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).2
      by_cases hed : minPeriod P ∣ e
      · apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        refine ⟨e / minPeriod P, Finset.mem_range.mpr ?_, Nat.div_mul_cancel hed⟩
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hem)
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨?_, hed⟩
        rcases Finset.mem_insert.mp he with he0 | hep
        · subst e
          exact False.elim (hed (dvd_zero _))
        · exact hep
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        have hjm : j ≤ P.length / minPeriod P := by
          simpa [Finset.mem_range] using hj
        have hmul : j * minPeriod P ≤ P.length := (Nat.le_div_iff_mul_le hp0).mp hjm
        by_cases hz : j * minPeriod P = 0
        · simp [periodSupport, hz]
        · apply Finset.mem_insert_of_mem
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_Icc.mpr ⟨by omega, hmul⟩, period_mul P hpper j⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp he).1
  · intro a ha b hb hab
    obtain ⟨hal, hau⟩ := hEb a ha
    obtain ⟨hbl, hbu⟩ := hEb b hb
    have ha0 : P.length - minPeriod P + 1 ≤ a := by omega
    have hb0 : P.length - minPeriod P + 1 ≤ b := by omega
    have hc : a - (P.length - minPeriod P + 1) ≡
        b - (P.length - minPeriod P + 1) [MOD minPeriod P] :=
      Nat.ModEq.sub_right ha0 hb0 hab
    have he := hc.eq_of_lt_of_lt (by omega) (by omega)
    omega

#print axioms solution
