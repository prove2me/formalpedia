-- Prove2me | solution 1 for LangTrotter.odd_trace_vanishes_for_integral_two_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:00:04.152698+00:00
-- url     : https://prove2.me/submissions/27fded51-cfdc-4437-8268-2c014a511abe

import Theorems.hex_74.hex_54.Thm_LangTrotter_trace_even_of_integral_root

open LangTrotter Filter

private theorem realLimit_zero {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n = 0) :
    realLimit f = 0 := by
  have hf : Tendsto f atTop (nhds 0) :=
    tendsto_const_nhds.congr' (h.mono fun _ he => he.symm)
  have hs : {L : ℝ | Tendsto f atTop (nhds L)} = {0} := by
    ext L
    exact ⟨fun hL => tendsto_nhds_unique hL hf, fun hL => (Set.mem_singleton_iff.mp hL) ▸ hf⟩
  rw [realLimit, hs, csSup_singleton]

theorem solution (A B r a : ℤ) (hr : r^3 + A*r + B = 0) (ha : Odd a) :
    (∀ N, count A B a N = 0) ∧
    (∀ m : ℕ, Even m → residueDensity A B a m = 0) ∧
    langTrotterConstant A B a = 0 := by
  classical
  have noMatch (p : ℕ) (hg : ModelGood A B p) : ¬ (2 : ℤ) ∣ trace A B p - a := by
    have hp2 : p ≠ 2 := by
      rintro rfl
      apply hg.2
      exact ⟨-8*(4*A^3+27*B^2), by unfold discriminant; push_cast; ring⟩
    obtain ⟨t, ht⟩ := trace_even_of_integral_root A B r hr p hg hp2
    obtain ⟨z, hz⟩ := ha
    rintro ⟨k, hk⟩
    omega
  have counts (N : ℕ) : count A B a N = 0 := by
    unfold count
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hg, ht⟩ := (Finset.mem_filter.mp hp).2
    exact noMatch p hg (by simp [ht])
  have densities (m : ℕ) (he : Even m) : residueDensity A B a m = 0 := by
    apply realLimit_zero
    apply Eventually.of_forall
    intro N
    have hzero : residueCount A B a m N = 0 := by
      unfold residueCount
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hg, hres⟩ := (Finset.mem_filter.mp hp).2
      have h2 : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast (even_iff_two_dvd.mp he)
      exact noMatch p hg (h2.trans (Int.dvd_of_emod_eq_zero hres))
    simp [residueRatio, hzero]
  refine ⟨counts, densities, ?_⟩
  have hz : ∀ᶠ n in atTop, densitySequence A B a n = 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have he := even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide : 0 < 2) hn)
    simp [densitySequence, densities _ he]
  simp [langTrotterConstant, realLimit_zero hz]
