-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.AdelicValuationDictionary.exists_clear
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:57:05.927857+00:00
-- url     : https://prove2.me/submissions/ccd3103f-8f64-4500-9227-c892ad123c2b

import Mathlib
set_option maxHeartbeats 400000

open NumberField IsDedekindDomain Matrix
noncomputable section

theorem solution {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (y : FiniteAdeleRing (𝓞 E) E)
    (hP : Valued.v (y P) ≤ 1) : ∃ s : 𝓞 E, s ∉ P.asIdeal ∧
      ∀ Q : HeightOneSpectrum (𝓞 E), Valued.v (algebraMap E (Q.adicCompletion E) (algebraMap (𝓞 E) E s) * y Q) ≤ 1 := by
  classical
  have hlocal : ∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → ∀ z : Q.adicCompletion E, ∃ s : 𝓞 E, s ∉ P.asIdeal ∧
      Valued.v (algebraMap E (Q.adicCompletion E) (algebraMap (𝓞 E) E s) * z) ≤ 1 := by
    intro Q hPQ z
    have hint : ∀ s : 𝓞 E, Valued.v (algebraMap E (Q.adicCompletion E) (algebraMap (𝓞 E) E s)) = Q.intValuation s := by
      intro s
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := E) Q s]
      exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := E) Q _
    by_cases hz : Valued.v z ≤ 1
    · refine ⟨1, ?_, ?_⟩
      · intro h; exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
      · simpa using hz
    · push Not at hz
      have hz0 : Valued.v z ≠ 0 := by
        intro h; rw [h] at hz; exact absurd hz (by simp)
      obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 hz0
      set k : ℕ := (Multiplicative.toAdd a).toNat with hk
      have hnot : ¬ (Q.asIdeal ^ k ≤ P.asIdeal) := by
        intro h
        have hle : Q.asIdeal ≤ P.asIdeal := P.isPrime.le_of_pow_le h
        have := Q.isMaximal.eq_of_le P.isPrime.ne_top hle
        exact hPQ (HeightOneSpectrum.ext this)
      obtain ⟨s, hsQ, hsP⟩ := SetLike.not_le_iff_exists.1 hnot
      refine ⟨s, hsP, ?_⟩
      rw [map_mul, hint]
      have h1 : Q.intValuation s ≤ WithZero.exp (-(k : ℤ)) :=
        (HeightOneSpectrum.intValuation_le_pow_iff_mem Q s k).2 hsQ
      calc Q.intValuation s * Valued.v z ≤ WithZero.exp (-(k : ℤ)) * Valued.v z := mul_le_mul_left h1 _
        _ ≤ 1 := by
          rw [← ha]
          have : (a : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd a) := rfl
          rw [this, ← WithZero.exp_add]
          rw [← WithZero.exp_zero]
          apply WithZero.exp_le_exp.2
          omega

  have hint2 : ∀ (Q : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E),
      Valued.v (algebraMap E (Q.adicCompletion E) (algebraMap (𝓞 E) E r)) = Q.intValuation r := by
    intro Q r
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := E) Q r]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := E) Q _
  have hint1 : ∀ (Q : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E),
      Valued.v (algebraMap E (Q.adicCompletion E) (algebraMap (𝓞 E) E r)) ≤ 1 := by
    intro Q r
    rw [hint2]
    exact HeightOneSpectrum.intValuation_le_one Q r
  -- the bad set is finite
  have hfin : {Q : HeightOneSpectrum (𝓞 E) | ¬ Valued.v (y Q) ≤ 1}.Finite := by
    have h : ∀ᶠ Q in Filter.cofinite, Valued.v (y Q) ≤ 1 := by
      filter_upwards [y.2] with Q hQ
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 E) (K := E) Q).1 hQ
    exact Filter.eventually_cofinite.1 h
  have hQP : ∀ Q ∈ hfin.toFinset, Q ≠ P := by
    intro Q hQ hQP
    rw [Set.Finite.mem_toFinset] at hQ
    exact hQ (hQP ▸ hP)
  choose! sQ hsQP hsQv using fun Q : HeightOneSpectrum (𝓞 E) => (fun h : Q ≠ P => hlocal Q h (y Q))
  refine ⟨∏ Q ∈ hfin.toFinset, sQ Q, ?_, ?_⟩
  · intro hmem
    haveI := P.isPrime
    rw [Ideal.IsPrime.prod_mem_iff] at hmem
    obtain ⟨Q, hQ, hm⟩ := hmem
    exact hsQP Q (hQP Q hQ) hm
  · intro Q'
    by_cases hQ' : Q' ∈ hfin.toFinset
    · rw [← Finset.mul_prod_erase _ _ hQ']
      have e : algebraMap E (Q'.adicCompletion E) (algebraMap (𝓞 E) E
            (sQ Q' * ∏ x ∈ hfin.toFinset.erase Q', sQ x)) * y Q' =
          (algebraMap E (Q'.adicCompletion E) (algebraMap (𝓞 E) E (sQ Q')) * y Q') *
            algebraMap E (Q'.adicCompletion E) (algebraMap (𝓞 E) E (∏ x ∈ hfin.toFinset.erase Q', sQ x)) := by
        simp only [map_mul]; ring
      rw [e, map_mul]
      calc Valued.v (algebraMap E (Q'.adicCompletion E) (algebraMap (𝓞 E) E (sQ Q')) * y Q') *
            Valued.v (algebraMap E (Q'.adicCompletion E) (algebraMap (𝓞 E) E (∏ x ∈ hfin.toFinset.erase Q', sQ x)))
          ≤ 1 * 1 := mul_le_mul' (hsQv Q' (hQP Q' hQ')) (hint1 _ _)
        _ = 1 := by simp
    · have hy : Valued.v (y Q') ≤ 1 := by
        by_contra hc
        exact hQ' (by simpa using hc)
      rw [map_mul]
      calc _ ≤ 1 * 1 := mul_le_mul' (hint1 _ _) hy
        _ = 1 := by simp
