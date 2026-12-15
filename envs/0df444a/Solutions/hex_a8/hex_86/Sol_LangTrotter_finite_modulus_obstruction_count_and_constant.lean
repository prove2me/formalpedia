-- Prove2me | solution 1 for LangTrotter.finite_modulus_obstruction_count_and_constant
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:59:58.938094+00:00
-- url     : https://prove2.me/submissions/6b50cec2-ff84-45ab-ad27-bbbc4a37158f

import Mathlib
import Definitions.hex_d7.hex_cf.Def_LangTrotter

open Filter LangTrotter
open scoped Classical

private theorem realLimit_of_tendsto {f : ℕ → ℝ} {L : ℝ}
    (h : Tendsto f atTop (nhds L)) : realLimit f = L := by
  have hs : {y : ℝ | Tendsto f atTop (nhds y)} = {L} := by
    ext y
    exact ⟨fun hy => tendsto_nhds_unique hy h, fun hy => (Set.mem_singleton_iff.mp hy) ▸ h⟩
  rw [realLimit, hs, csSup_singleton]

private theorem primeCount_grows :
    Tendsto (fun N => (primeCount N : ℝ)) atTop atTop := by
  have hp (N : ℕ) : primeCount N = N.primeCounting := by
    classical
    simp [primeCount, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  simpa only [hp, Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp Nat.tendsto_primeCounting

theorem solution (A B a : ℤ) (m : ℕ) (hm : 0 < m)
    (obstruction : ∀ p : ℕ, ModelGood A B p → (m : ℤ) ∣ trace A B p - a → p ∣ m) :
    (∀ N : ℕ, count A B a N =
      (m.primeFactors.filter fun p => p ≤ N ∧ ModelGood A B p ∧ trace A B p = a).card) ∧
    (∀ d : ℕ, m ∣ d → residueDensity A B a d = 0) ∧
    (∀ n : ℕ, m ≤ n → densitySequence A B a n = 0) ∧
    langTrotterConstant A B a = 0 := by
  classical
  have exactCount (N : ℕ) : count A B a N =
      (m.primeFactors.filter fun p => p ≤ N ∧ ModelGood A B p ∧ trace A B p = a).card := by
    unfold count
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpN, hg, he⟩
      exact ⟨⟨hg.1, obstruction p hg (by rw [he, sub_self]; exact dvd_zero _), hm.ne'⟩,
        by omega, hg, he⟩
    · rintro ⟨_, hpN, hg, he⟩
      exact ⟨by omega, hg, he⟩
  have dens (d : ℕ) (hd : m ∣ d) : residueDensity A B a d = 0 := by
    have bound (N : ℕ) : residueCount A B a d N ≤ m.primeFactors.card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hg, hres⟩ := (Finset.mem_filter.mp hp).2
      have hdz : (m : ℤ) ∣ (d : ℤ) := by exact_mod_cast hd
      exact Nat.mem_primeFactors.mpr
        ⟨hg.1, obstruction p hg (hdz.trans (Int.dvd_of_emod_eq_zero hres)), hm.ne'⟩
    apply realLimit_of_tendsto
    apply squeeze_zero (g := fun N => (m.primeFactors.card : ℝ) / primeCount N)
    · intro N; unfold residueRatio; positivity
    · intro N
      exact div_le_div_of_nonneg_right (by exact_mod_cast bound N) (Nat.cast_nonneg _)
    · exact primeCount_grows.const_div_atTop _
  have tailZero (n : ℕ) (hn : m ≤ n) : densitySequence A B a n = 0 := by
    simp [densitySequence, dens _ (Nat.dvd_factorial hm hn)]
  refine ⟨exactCount, dens, tailZero, ?_⟩
  have hz : Tendsto (densitySequence A B a) atTop (nhds 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn => (tailZero n hn).symm)
  simp [langTrotterConstant, realLimit_of_tendsto hz]
