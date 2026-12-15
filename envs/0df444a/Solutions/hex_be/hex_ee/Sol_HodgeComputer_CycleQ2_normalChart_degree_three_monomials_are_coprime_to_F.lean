-- Prove2me | solution 1 for HodgeComputer.CycleQ2.normalChart_degree_three_monomials_are_coprime_to_F
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-15T18:22:48.811334+00:00
-- url     : https://prove2.me/submissions/de5e0149-b5da-4ab8-b69f-1fc863ab0688

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.Prime.Defs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.CycleQ2.n

noncomputable section

open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial

private abbrev Xi (i : Fin 6) : AmbientPoly n := X (R := ℂ) i

/-- The probe point attached to the variable `X_i`: the `i`-th coordinate is `0` and every
other coordinate is `1`. -/
private def probe (i : Fin 6) : Fin 6 → ℂ := fun j => if j.val = i.val then 0 else 1

private lemma eval_probe_Xi (i : Fin 6) : eval (probe i) (Xi i) = 0 := by
  rw [eval_X]
  simp [probe]

private lemma eval_probe_F_ne (i : Fin 6) : eval (probe i) F ≠ 0 := by
  fin_cases i <;> simp only [F, eval_add, eval_mul, eval_pow, eval_C, eval_X, probe] <;> norm_num

/-- **No variable divides the cyclic sextic.**  The probe point kills `X_i` and leaves `F`
nonzero, so `X_i` cannot divide `F`. -/
private lemma not_Xi_dvd_F (i : Fin 6) : ¬ (Xi i ∣ F) := by
  intro h
  have hdiv : eval (probe i) (Xi i) ∣ eval (probe i) F := map_dvd (eval (probe i)) h
  rw [eval_probe_Xi i] at hdiv
  have hz : eval (probe i) F = 0 := (zero_dvd_iff).mp hdiv
  exact eval_probe_F_ne i hz

/-- `F` is coprime to each variable, by irreducibility of the variables. -/
private lemma isRelPrime_F_Xi (i : Fin 6) : IsRelPrime F (Xi i) := by
  have hirr : Irreducible (Xi i) :=
    (X_prime (R := ℂ) (σ := (Fin 6)) (i := i)).irreducible
  exact isRelPrime_comm.1 ((hirr.isRelPrime_iff_not_dvd).2 (not_Xi_dvd_F i))

/-- **Transport law.**  A prime dividing a product of polynomials divides one of the
factors. -/
private lemma prime_dvd_of_finset_prod {t : Finset (Fin 6)} (g : Fin 6 → AmbientPoly n)
    (d : AmbientPoly n) (hd : Prime d) :
    d ∣ ∏ i ∈ t, g i → ∃ i ∈ t, d ∣ g i := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      intro h
      have h1 : d ∣ 1 := by simpa using h
      exact (hd.not_dvd_one h1).elim
  | @insert a t ha ih =>
      intro h
      rw [Finset.prod_insert ha] at h
      rcases hd.dvd_or_dvd h with h' | h'
      · exact ⟨a, Finset.mem_insert_self a t, h'⟩
      · obtain ⟨i, hi, hi'⟩ := ih h'
        exact ⟨i, Finset.mem_insert_of_mem hi, hi'⟩

/-- **Uniform coprimality.**  Every nonzero monomial is coprime to `F`. -/
private lemma isRelPrime_F_monomial (v : Fin 6 →₀ ℕ) :
    IsRelPrime F (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly n) := by
  rw [isRelPrime_comm]
  have hm : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly n) ≠ 0 := by
    simp [MvPolynomial.monomial_eq_zero]
  refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hm).mpr ?_
  intro d hdPow hdF hdPrime
  have hprod : (∏ i ∈ v.support, (Xi i) ^ (v i)) = (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly n) := by
    have h := MvPolynomial.prod_X_pow_eq_monomial (s := v) (σ := (Fin 6)) (R := ℂ)
    exact h
  have hdprod : d ∣ ∏ i ∈ v.support, (Xi i) ^ (v i) := by
    rw [hprod]
    exact hdPow
  obtain ⟨i, hi, hdi⟩ := prime_dvd_of_finset_prod (fun i => (Xi i) ^ (v i)) d hdPrime hdprod
  have hdX : d ∣ Xi i := hdPrime.dvd_of_dvd_pow hdi
  have hAssoc : Associated d (Xi i) :=
    (hdPrime.dvd_prime_iff_associated (X_prime (R := ℂ) (σ := (Fin 6)) (i := i))).mp hdX
  have hXiF : Xi i ∣ F := hAssoc.symm.dvd.trans hdF
  exact not_Xi_dvd_F i hXiF

theorem solution :
    ∀ (v : Fin 6 →₀ ℕ),
      (v = Finsupp.single 0 3 ∨
        v = Finsupp.single 0 2 + Finsupp.single 4 1 ∨
        v = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1 ∨
        v = Finsupp.single 0 1 + Finsupp.single 3 1 + Finsupp.single 5 1 ∨
        v = Finsupp.single 0 1 + Finsupp.single 4 2 ∨
        v = Finsupp.single 1 1 + Finsupp.single 3 1 + Finsupp.single 4 1 ∨
        v = Finsupp.single 2 3 ∨
        v = Finsupp.single 2 1 + Finsupp.single 3 2 ∨
        v = Finsupp.single 3 1 + Finsupp.single 4 1 + Finsupp.single 5 1 ∨
        v = Finsupp.single 4 3) →
      IsRelPrime F (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly n) := by
  intro v hv
  rcases hv with h | h | h | h | h | h | h | h | h | h <;>
    (subst h; exact isRelPrime_F_monomial _)
