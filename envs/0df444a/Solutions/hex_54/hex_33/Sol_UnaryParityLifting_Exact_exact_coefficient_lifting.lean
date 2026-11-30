-- Prove2me | solution 1 for UnaryParityLifting.Exact.exact_coefficient_lifting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:12:24.543656+00:00
-- url     : https://prove2.me/submissions/b2a4a4ac-077c-44d0-aadc-e2f9faf95713

import Mathlib
import Definitions.hex_45.hex_41.Def_UnaryParityLifting_Exact_averaging
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations
import Theorems.hex_47.hex_84.Thm_UnaryParityLifting_Exact_averaged_certificate
import Theorems.hex_80.hex_a2.Thm_UnaryParityLifting_Exact_fourier_repair
import Theorems.hex_27.hex_9a.Thm_UnaryParityLifting_Exact_Aux_multilinear_eq_of_cube_eq
import Theorems.hex_4a.hex_a1.Thm_UnaryParityLifting_Exact_Aux_clause_polynomial_basics
import Theorems.hex_30.hex_1c.Thm_UnaryParityLifting_Exact_Aux_conical_polynomial_basics
import Theorems.hex_53.hex_40.Thm_UnaryParityLifting_Exact_Aux_conical_combination

open UnaryParityLifting.Exact

namespace MAINLift

theorem ml_add {V : Type*} {p q : MvPolynomial V ℝ} (hp : Multilinear p) (hq : Multilinear q) :
    Multilinear (p + q) := by
  classical
  intro d hd v
  have := MvPolynomial.support_add hd
  rcases Finset.mem_union.1 this with h | h
  · exact hp d h v
  · exact hq d h v

theorem ml_C_mul {V : Type*} (a : ℝ) {p : MvPolynomial V ℝ} (hp : Multilinear p) :
    Multilinear (MvPolynomial.C a * p) := by
  intro d hd v
  apply hp d _ v
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [MvPolynomial.coeff_C_mul] at hd
  intro h; apply hd; rw [h, mul_zero]

theorem ml_one {V : Type*} : Multilinear (1 : MvPolynomial V ℝ) := by
  classical
  intro d hd v
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
  by_cases h : (0 : V →₀ ℕ) = d
  · subst h; simp
  · exact absurd (if_neg h) hd

theorem ml_sum {V ι : Type*} (s : Finset ι) (p : ι → MvPolynomial V ℝ)
    (hp : ∀ i ∈ s, Multilinear (p i)) : Multilinear (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d hd; simp at hd
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ml_add (hp a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)))

theorem mass_arith (S T K B : ℝ) (hS : S ≤ T) (hT : 0 ≤ T) (_hK0 : 0 ≤ K) (hK : K ≤ 1 / 2)
    (hB : 1 ≤ B) (hKT : K ≤ T) (a b c : ℝ) (ha : a ≤ S) (hb : b ≤ T * B) (hc : c ≤ B * K) :
    (1 - K)⁻¹ * (a + b + c) ≤ 6 * T * B := by
  have h1 : 0 < 1 - K := by linarith
  have h2 : (1 - K)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h1 (by norm_num)]; linarith
  have h3 : a + b + c ≤ 3 * T * B := by
    have : B * K ≤ T * B := by
      have hB0 : 0 ≤ B := by linarith
      nlinarith
    nlinarith
  have h4 : 0 ≤ (1 - K)⁻¹ := inv_nonneg.2 h1.le
  by_cases hab : 0 ≤ a + b + c
  · calc (1 - K)⁻¹ * (a + b + c) ≤ 2 * (3 * T * B) := by
          apply mul_le_mul h2 h3 hab (by norm_num)
      _ = 6 * T * B := by ring
  · push Not at hab
    have : (1 - K)⁻¹ * (a + b + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4 hab.le
    have : 0 ≤ 6 * T * B := by positivity
    linarith

end MAINLift

open MAINLift

theorem solution (m N w S R : ℕ) (g : (Fin m → Bool) → Bool)
    (hg : Function.Surjective g) (hstifling : LiftSAParity.IsOneStifling g)
    (hN : 1 ≤ N) (hS : 1 ≤ S) (F : LiftSAParity.CNF (Fin N))
    (hF : WidthAtMost F w) (enc : EncodingCharge (Fin N × Fin m))
    (hcert : HasParityCertificate (LiftSAParity.lift F g) enc S)
    (hwR : w ≤ R) (hRN : R ≤ N)
    (hsmall : (normalizationBudget m N S : ℝ) * errorBound g R ≤ 1 / 2) :
    ∃ q : RealCertificate F,
      q.IsExact ∧ q.DegreeLE R ∧
      q.mass ≤ 6 * (normalizationBudget m N S : ℝ) * (2 : ℝ) ^ R ∧
      q.axiomSupport ≤ S := by
  classical
  have hR1 : 1 ≤ R := le_trans hF.1 hwR
  have hTS : (S : ℝ) ≤ (normalizationBudget m N S : ℝ) := by
    unfold normalizationBudget
    push_cast
    have : (0 : ℝ) ≤ S := by positivity
    have : (0 : ℝ) ≤ (m : ℝ) * N := by positivity
    nlinarith
  have hT0 : (0 : ℝ) ≤ (normalizationBudget m N S : ℝ) := by positivity
  have hB1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
  by_cases hemp : ∅ ∈ F
  · -- an empty clause refutes F on its own
    let C0 : {C // C ∈ F} := ⟨∅, hemp⟩
    refine ⟨⟨fun C => if C = C0 then 1 else 0, ⟨fun _ => 0⟩⟩, ?_, ?_, ?_, ?_⟩
    · unfold RealCertificate.IsExact ConicalRepresentation.polynomial
      simp only [NNReal.coe_zero, MvPolynomial.C_0, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single C0]
      · simp [C0, clausePolynomial]
      · intro C _ hC; simp [hC]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine ⟨?_, ?_⟩
      · intro C hC
        by_cases h : C = C0
        · subst h; simp [C0]
        · simp [h] at hC
      · intro t ht; exact absurd rfl ht
    · unfold RealCertificate.mass ConicalRepresentation.mass
      simp only [NNReal.coe_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single C0]
      · simp only [if_true, NNReal.coe_one]
        have : (1 : ℝ) ≤ normalizationBudget m N S := le_trans (by exact_mod_cast hS) hTS
        nlinarith
      · intro C _ hC; simp [hC]
      · intro h; exact absurd (Finset.mem_univ _) h
    · unfold RealCertificate.axiomSupport
      calc (Finset.univ.filter (fun C => (if C = C0 then (1 : NNReal) else 0) ≠ 0)).card
          ≤ ({C0} : Finset {C // C ∈ F}).card := by
            apply Finset.card_le_card
            intro C hC
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
            by_cases h : C = C0
            · simp [h]
            · simp [h] at hC
        _ = 1 := Finset.card_singleton _
        _ ≤ S := hS
  · have hne : ∀ C ∈ F, C.Nonempty := by
      intro C hC
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl; exact hemp hC
    obtain ⟨β, J, E, hid, hβsum, hβsupp, hJdeg, hJmass, _hJval, _hE0, hEspec, hEdeg, -⟩ :=
      averaged_certificate m N w S R g hg hstifling hN hS F hF hne hR1 hRN enc hcert
    obtain ⟨p, hpml, hpdeg, hpev⟩ := hEdeg hwR
    have hpE : (fun z : Fin N → Bool => MvPolynomial.eval (fun i => realBit (z i)) p) = E :=
      funext hpev
    obtain ⟨J', hJ'deg, hJ'mass, hJ'poly⟩ := fourier_repair N R hR1 hRN p hpml hpdeg
    rw [hpE] at hJ'mass hJ'poly
    set K := FourierEntropyApprox.spectralNorm E with hKdef
    have hK0 : 0 ≤ K := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hK : K ≤ 1 / 2 := le_trans hEspec hsmall
    have h1K : 0 < 1 - K := by linarith
    set c : ℝ := (1 - K)⁻¹ with hc
    have hc0 : 0 ≤ c := inv_nonneg.2 h1K.le
    let cn : NNReal := ⟨c, hc0⟩
    have hcn : (cn : ℝ) = c := rfl
    obtain ⟨Jt, hJtval, hJtmass, hJtdeg, hJtpoly⟩ :=
      Aux.conical_combination (Finset.univ : Finset (Fin 2)) (fun _ => cn) ![J, J']
    have hJdegs : ∀ i : Fin 2, (![J, J'] i).DegreeLE R := by
      intro i; fin_cases i
      · exact hJdeg
      · exact hJ'deg
    refine ⟨⟨fun C => cn * β C, Jt⟩, ?_, ?_, ?_, ?_⟩
    · -- exact formal identity
      unfold RealCertificate.IsExact
      simp only
      apply Aux.multilinear_eq_of_cube_eq
      · apply ml_sum
        intro C _
        apply ml_C_mul
        exact ((Aux.clause_polynomial_basics C.val).1 (hF.2.1 C.val C.2))
      · exact ml_add ml_one (Aux.conical_polynomial_basics Jt).1
      · intro x
        rw [MvPolynomial.eval_add, map_one, (Aux.conical_polynomial_basics Jt).2.2 x |>.1,
          hJtval x, MvPolynomial.eval_sum]
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C,
          (Aux.clause_polynomial_basics _).2.2, NNReal.coe_mul]
        have hJ'x : J'.value x = E x + K := by
          rw [← (Aux.conical_polynomial_basics J').2.2 x |>.1, hJ'poly]
          simp [hpev]
        have hsum : ∑ C : {C // C ∈ F}, (cn : ℝ) * (β C : ℝ) * clauseIndicator C.val x =
            c * (1 + J.value x + E x) := by
          rw [← hid x, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun C _ => ?_)
          rw [hcn, mul_assoc]
        rw [hsum, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcn]
        rw [hJ'x]
        have : c * (1 - K) = 1 := inv_mul_cancel₀ h1K.ne'
        linear_combination this
    · refine ⟨?_, ?_⟩
      · intro C hC
        have hb : β C ≠ 0 := by
          intro h; apply hC; simp [h]
        exact le_trans (hF.2.2 C.val C.2) hwR
      · exact hJtdeg R (fun i _ _ => hJdegs i)
    · unfold RealCertificate.mass
      simp only
      rw [hJtmass, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_mul, hcn]
      have : ∑ C : {C // C ∈ F}, c * (β C : ℝ) + (c * J.mass + c * J'.mass) =
          (1 - K)⁻¹ * ((∑ C : {C // C ∈ F}, (β C : ℝ)) + J.mass + J'.mass) := by
        rw [← Finset.mul_sum]; ring
      rw [this]
      have hKT : K ≤ (normalizationBudget m N S : ℝ) := by
        have : (1 : ℝ) ≤ normalizationBudget m N S := le_trans (by exact_mod_cast hS) hTS
        linarith
      exact mass_arith _ _ K _ hTS hT0 hK0 hK hB1 hKT _ _ _ hβsum hJmass hJ'mass
    · unfold RealCertificate.axiomSupport
      refine le_trans (le_of_eq ?_) hβsupp
      congr 1
      apply Finset.filter_congr
      intro C _
      have hcn0 : cn ≠ 0 := by
        intro h
        have h2 : c ≠ 0 := inv_ne_zero h1K.ne'
        apply h2; rw [← hcn, h]; rfl
      constructor
      · intro h h'; apply h; simp [h']
      · intro h h'; exact h ((mul_eq_zero.1 h').resolve_left hcn0)
