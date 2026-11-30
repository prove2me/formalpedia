-- Prove2me | solution 1 for CyclicForrelation.Even.collision_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-11-27T16:56:21.046851+00:00
-- url     : https://prove2.me/submissions/2b12d00a-8735-4e5e-b77a-51bd6853f453

import Theorems.hex_a3.hex_81.Thm_CyclicForrelation_Even_multi_shift_identity
import Theorems.hex_c0.hex_a7.Thm_CyclicForrelation_Even_fixed_queries_success_bound
import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity
import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

open CyclicForrelation.Even MeasureTheory

theorem solution (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (q : ℕ) (hq : Achievable n (2 * m) ε (2 / 3) q) :
    (cubeSize n : ℝ) ^ (m - 1) ≤ 3 * ((q : ℝ) / m) ^ m := by
  classical
  obtain ⟨A, hcost, hest⟩ := hq
  letI : MeasurableSpace A.Seed := A.seedMeasurable
  haveI : IsProbabilityMeasure A.law := A.probability
  have hNpos : (0 : ℝ) < (cubeSize n : ℝ) := by
    have h : 0 < cubeSize n := by
      first
        | exact Nat.two_pow_pos n
        | (unfold cubeSize; positivity)
    exact_mod_cast h
  have hPpos : (0 : ℝ) < (cubeSize n : ℝ) ^ (m - 1) := pow_pos hNpos _
  -- Proposition 3: on Construction 2 the normalized cyclic trace is the hidden sign.
  have htr : ∀ ω : MultiShiftSeed n m,
      traceTarget n (2 * m) (fun p => constructionTwo ω p.1 p.2) = signValue ω.2.2 := by
    intro ω
    first
      | exact (multi_shift_identity n m hm ω).1
      | (unfold traceTarget; exact (multi_shift_identity n m hm ω).1)
  -- Success events of the algorithm on the hard inputs.
  obtain ⟨E, hE⟩ : ∃ E : MultiShiftSeed n m → Set A.Seed, E = fun ω =>
      {s | |runAlgorithm A (fun p => constructionTwo ω p.1 p.2) s -
        traceTarget n (2 * m) (fun p => constructionTwo ω p.1 p.2)| ≤ ε} := ⟨_, rfl⟩
  have hEω : ∀ ω s, s ∈ E ω →
      |A.output s ((A.queries s).map (fun p => constructionTwo ω p.1 p.2)) -
        signValue ω.2.2| ≤ ε := by
    intro ω s hs
    rw [hE] at hs
    have h1 : |runAlgorithm A (fun p => constructionTwo ω p.1 p.2) s -
        traceTarget n (2 * m) (fun p => constructionTwo ω p.1 p.2)| ≤ ε := hs
    rw [htr ω] at h1
    exact h1
  have hmeas : ∀ ω, MeasurableSet (E ω) := by
    intro ω
    rw [hE]
    exact (hest _).1
  have hlow : ∀ ω, ENNReal.ofReal (2 / 3) ≤ A.law (E ω) := by
    intro ω
    rw [hE]
    exact (hest _).2
  -- For each fixed seed of the algorithm, few hard inputs are answered correctly.
  have hcnt : ∀ s : A.Seed,
      (((Finset.univ.filter (fun ω : MultiShiftSeed n m => s ∈ E ω)).card : ℕ) : ℝ) ≤
        (1 / 2 + ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1))) *
          (Fintype.card (MultiShiftSeed n m) : ℝ) := by
    intro s
    have h := fixed_queries_success_bound n m hm ε hε1 q (A.queries s) (hcost s) (A.output s)
    have hsub : Finset.univ.filter (fun ω : MultiShiftSeed n m => s ∈ E ω) ⊆
        Finset.univ.filter (fun ω : MultiShiftSeed n m =>
          |A.output s ((A.queries s).map (fun p => constructionTwo ω p.1 p.2)) -
            signValue ω.2.2| ≤ ε) := by
      intro ω hω
      rw [Finset.mem_filter] at hω ⊢
      exact ⟨Finset.mem_univ _, hEω ω s hω.2⟩
    have hc : (((Finset.univ.filter (fun ω : MultiShiftSeed n m => s ∈ E ω)).card : ℕ) : ℝ) ≤
        (((Finset.univ.filter (fun ω : MultiShiftSeed n m =>
          |A.output s ((A.queries s).map (fun p => constructionTwo ω p.1 p.2)) -
            signValue ω.2.2| ≤ ε)).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine hc.trans ?_
    first
      | exact h
      | convert h
  -- Double counting: ∑_ω P[E ω] = ∫ #{ω : s ∈ E ω} ds.
  have hsum : ∑ ω : MultiShiftSeed n m, A.law (E ω) =
      ∫⁻ s, ∑ ω : MultiShiftSeed n m, (E ω).indicator (1 : A.Seed → ENNReal) s ∂A.law := by
    rw [lintegral_finset_sum _ (fun ω _ => measurable_one.indicator (hmeas ω))]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [lintegral_indicator_one (hmeas ω)]
  have hpt : ∀ s : A.Seed,
      ∑ ω : MultiShiftSeed n m, (E ω).indicator (1 : A.Seed → ENNReal) s ≤
        ENNReal.ofReal ((1 / 2 + ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1))) *
          (Fintype.card (MultiShiftSeed n m) : ℝ)) := by
    intro s
    have heq : ∑ ω : MultiShiftSeed n m, (E ω).indicator (1 : A.Seed → ENNReal) s =
        (((Finset.univ.filter (fun ω : MultiShiftSeed n m => s ∈ E ω)).card : ℕ) : ENNReal) := by
      first
        | (simp only [Set.indicator_apply, Pi.one_apply]; rw [Finset.sum_boole]; done)
        | (simp only [Set.indicator_apply, Pi.one_apply]; rw [Finset.sum_boole]; congr 1)
        | (simp [Set.indicator_apply, Finset.sum_boole]; done)
        | (simp [Set.indicator_apply])
    rw [heq, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hcnt s)
  have hq0 : (0 : ℝ) ≤ (1 / 2 + ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1))) *
      (Fintype.card (MultiShiftSeed n m) : ℝ) := by positivity
  have hchain : ∑ _ω : MultiShiftSeed n m, ENNReal.ofReal (2 / 3) ≤
      ENNReal.ofReal ((1 / 2 + ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1))) *
        (Fintype.card (MultiShiftSeed n m) : ℝ)) := by
    refine le_trans (Finset.sum_le_sum (fun ω _ => hlow ω)) ?_
    rw [hsum]
    calc _ ≤ ∫⁻ _s, ENNReal.ofReal ((1 / 2 + ((q : ℝ) / m) ^ m /
            (2 * (cubeSize n : ℝ) ^ (m - 1))) * (Fintype.card (MultiShiftSeed n m) : ℝ))
            ∂A.law := lintegral_mono hpt
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card (MultiShiftSeed n m))),
    ENNReal.ofReal_le_ofReal_iff hq0] at hchain
  -- Real arithmetic: 2/3 ≤ 1/2 + (q/m)^m / (2 N^(m-1)).
  have hcard : (0 : ℝ) < (Fintype.card (MultiShiftSeed n m) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h2 : (2 / 3 : ℝ) * (Fintype.card (MultiShiftSeed n m) : ℝ) ≤
      (1 / 2 + ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1))) *
        (Fintype.card (MultiShiftSeed n m) : ℝ) := by linarith
  have h3 := le_of_mul_le_mul_right h2 hcard
  have h4 : 1 / 6 ≤ ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1)) := by linarith
  rw [le_div_iff₀ (by linarith)] at h4
  linarith
